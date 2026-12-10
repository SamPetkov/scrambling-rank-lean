/-
Copyright 2026 Samuil Petkov. Released under the Apache License 2.0 (see LICENSE).
Formalization of SolveAll Problem:
  "Linear-in-r rank-deficiency bounds for random linear scrambling"
  (Zexin Pan, "Quasi-Monte Carlo confidence intervals using quantiles of randomized nets",
   arXiv:2504.19138v2, Section 2.1, Section 2.3, Section 4 Definition 2, Theorem 9,
   Corollary 5, Theorem 10, Remark 8, Appendix E; The Annals of Statistics, Vol. 54,
   No. 3, pp. 1622-1647, June 2026).

Main results proved with zero `sorry`, zero custom axioms, and exact E = ∞ semantics:
  1. Universal refined lower bound (`rankDeficiency_ge_refined`): for all s ≥ 1, m ≥ 1, r ≥ 1,
     all truncations t : Fin s → ℕ with t j ≤ m and ∑ j, t j = m + r, and ALL generating
     matrices G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2) (singular or nonsingular),
       R_{m,r}(G) ≥ m * r - ∑ j, ∑ u ∈ Finset.range (t j), min r u.
  2. Quadratic small/linear-r lower bound (`rankDeficiency_ge_quadratic`): for all s ≥ 2,
     m ≥ 1, r ≥ 1 with (s - 1) * r ≤ m and ALL G,
       R_{m,r}(G) ≥ ((s - 2) * r² + s * r) / 2.
  3. Full-r lower bound (`rankDeficiency_ge_full_m`): for all s ≥ 2, m ≥ 1 and ALL G,
       R_{m,(s-1)m}(G) ≥ ((s - 2) * m² + s * m) / 2.
  4. Universal disproof for all s ≥ 3 in BOTH the unrestricted Remark 8 / SolveAll regime
     (`disproof_for_dim_ge_three`) AND the linear-r regime 1 ≤ r ≤ α * m for every
     slope α > 0 (`disproof_linear_r_regime`).
  5. Exact positive characterizations for s ≤ 2 under exact E = ∞ semantics:
     - s = 1 (`exact_rankDeficiency_dim_one`): R_{m,r}(G) = 0 for every invertible G₀.
     - s = 2 (`exact_rankDeficiency_dim_two_antidiag`): R_{m,r}(I_m, J_m) = min(r, m),
       which is globally optimal across all pairs G (`rankDeficiency_ge_min_dim_two`).
  6. Master sharp dichotomy (`sharp_dichotomy` & `sharp_dichotomy_arbitrary`):
     Existence of C > 0 and generating matrices achieving R_{m,r} ≤ C * r * log₂(m + 1)
     for all m, r ≥ 1 holds if and only if s ≤ 2.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SolveAll.LinearScramblingRankDeficiency

open scoped BigOperators Matrix

local instance : Field (ZMod 2) :=
  { (inferInstance : CommRing (ZMod 2)) with
    inv := id
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_inv_cancel := fun a ha => by fin_cases a <;> simp_all
    inv_zero := rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-! ### Section 0: Exact Real Base-2 Logarithm (`log2`) and `ZMod 2` Utilities -/

/-- Exact real base-2 logarithm on `(0, ∞)` defined via its Dedekind cut over `ℚ`
(`p / q ≤ log₂ x ↔ 2^p ≤ x^q`), extended by `0` on `x ≤ 0`.
Uniqueness (`log2_unique`) certifies that `log2` agrees identically with the standard
real base-2 logarithm on all of `(0, ∞)`. -/
noncomputable def log2 (x : ℝ) : ℝ :=
  if 0 < x then
    sSup { t : ℝ | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ t = (p : ℝ) / (q : ℝ) ∧ (2 : ℝ) ^ p ≤ x ^ q }
  else 0

lemma two_zpow_pos (z : ℤ) : (0 : ℝ) < (2 : ℝ) ^ z :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) z

lemma two_zpow_nonneg (z : ℤ) : (0 : ℝ) ≤ (2 : ℝ) ^ z :=
  le_of_lt (two_zpow_pos z)

private lemma two_zpow_le_iff {a b : ℤ} : ((2 : ℝ) ^ a ≤ (2 : ℝ) ^ b) ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hgt : (2 : ℝ) ^ b < (2 : ℝ) ^ a :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
    linarith
  · intro h
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ]
    linarith

private lemma log2_cut_nonempty {x : ℝ} (hx : 0 < x) :
    { t : ℝ | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ t = (p : ℝ) / (q : ℝ) ∧ (2 : ℝ) ^ p ≤ x ^ q }.Nonempty := by
  obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
  let p : ℤ := -(N : ℤ)
  refine ⟨(p : ℝ) / (1 : ℕ), p, 1, by omega, rfl, ?_⟩
  have h1 : x⁻¹ ≤ (2 : ℝ) ^ N := le_trans (le_of_lt hN) (nat_le_two_pow N)
  have h2 : ((2 : ℝ) ^ N)⁻¹ ≤ x := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [inv_le_comm₀ hpos hx]
    exact h1
  simpa [p, zpow_neg, zpow_natCast] using h2

private lemma log2_cut_bddAbove {x : ℝ} (hx : 0 < x) :
    BddAbove { t : ℝ | ∃ (p : ℤ) (q : ℕ), 0 < q ∧ t = (p : ℝ) / (q : ℝ) ∧ (2 : ℝ) ^ p ≤ x ^ q } := by
  obtain ⟨M, hM⟩ := exists_nat_gt x
  refine ⟨(M : ℝ), ?_⟩
  rintro t ⟨p, q, hq, rfl, hpq⟩
  have hxM : x ≤ (2 : ℝ) ^ M := le_trans (le_of_lt hM) (nat_le_two_pow M)
  have hpow : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ ((M * q : ℕ) : ℤ) := by
    calc (2 : ℝ) ^ p ≤ x ^ q := hpq
      _ ≤ ((2 : ℝ) ^ M) ^ q := pow_le_pow_left₀ (le_of_lt hx) hxM q
      _ = (2 : ℝ) ^ (M * q) := by rw [← pow_mul]
      _ = (2 : ℝ) ^ ((M * q : ℕ) : ℤ) := by rw [zpow_natCast]
  have hp_le : p ≤ (M * q : ℕ) := two_zpow_le_iff.mp hpow
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_le_iff₀ hqpos]
  have hp_real : (p : ℝ) ≤ ((M * q : ℕ) : ℝ) := by exact_mod_cast hp_le
  simpa [Nat.cast_mul] using hp_real

lemma div_le_log2_of_zpow_le {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p ≤ x ^ q) : (p : ℝ) / (q : ℝ) ≤ log2 x := by
  unfold log2
  rw [if_pos hx]
  exact le_csSup (log2_cut_bddAbove hx) ⟨p, q, hq, rfl, h⟩

lemma log2_le_div_of_le_zpow {x : ℝ} (hx : 0 < x) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : x ^ q ≤ (2 : ℝ) ^ p) : log2 x ≤ (p : ℝ) / (q : ℝ) := by
  unfold log2
  rw [if_pos hx]
  apply csSup_le (log2_cut_nonempty hx)
  rintro t ⟨p', q', hq', rfl, hpq'⟩
  have h1 : (2 : ℝ) ^ (p' * (q : ℤ)) ≤ (2 : ℝ) ^ (p * (q' : ℤ)) := by
    calc (2 : ℝ) ^ (p' * (q : ℤ))
        = ((2 : ℝ) ^ p') ^ q := by rw [zpow_mul, zpow_natCast]
      _ ≤ (x ^ q') ^ q := pow_le_pow_left₀ (two_zpow_nonneg p') hpq' q
      _ = (x ^ q) ^ q' := by rw [← pow_mul, mul_comm q' q, pow_mul]
      _ ≤ ((2 : ℝ) ^ p) ^ q' := pow_le_pow_left₀ (pow_nonneg (le_of_lt hx) q) h q'
      _ = (2 : ℝ) ^ (p * (q' : ℤ)) := by rw [zpow_mul, zpow_natCast]
  have h2 : p' * (q : ℤ) ≤ p * (q' : ℤ) := two_zpow_le_iff.mp h1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq'pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'
  rw [div_le_div_iff₀ hq'pos hqpos]
  exact_mod_cast h2

lemma log2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  unfold log2
  rw [if_pos hx, if_pos hy]
  apply csSup_le_csSup (log2_cut_bddAbove hy) (log2_cut_nonempty hx)
  rintro t ⟨p, q, hq, rfl, hpq⟩
  exact ⟨p, q, hq, rfl, le_trans hpq (pow_le_pow_left₀ (le_of_lt hx) hxy q)⟩

lemma log2_two_zpow (z : ℤ) : log2 ((2 : ℝ) ^ z) = (z : ℝ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ z := two_zpow_pos z
  apply le_antisymm
  · have h := log2_le_div_of_le_zpow hpos (p := z) (q := 1) (by omega) (by simp)
    simpa using h
  · have h := div_le_log2_of_zpow_le hpos (p := z) (q := 1) (by omega) (by simp)
    simpa using h

lemma log2_two_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  simpa [zpow_natCast] using log2_two_zpow (n : ℤ)

lemma log2_one : log2 1 = 0 := by
  simpa using log2_two_zpow 0

lemma log2_two : log2 2 = 1 := by
  simpa using log2_two_zpow 1

private lemma exists_zpow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ p : ℤ, (2 : ℝ) ^ p ≤ x ∧ x < (2 : ℝ) ^ (p + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
  obtain ⟨M, hM⟩ := exists_nat_gt x
  have hlow : (2 : ℝ) ^ (-(N : ℤ)) ≤ x := by
    have h1 : x⁻¹ ≤ (2 : ℝ) ^ N := le_trans (le_of_lt hN) (nat_le_two_pow N)
    have h2 : ((2 : ℝ) ^ N)⁻¹ ≤ x := (inv_le_comm₀ (by positivity) hx).mpr h1
    simpa [zpow_neg, zpow_natCast] using h2
  have hhigh : x < (2 : ℝ) ^ (M : ℤ) := by
    calc x < (M : ℝ) := hM
      _ ≤ (2 : ℝ) ^ M := nat_le_two_pow M
      _ = (2 : ℝ) ^ (M : ℤ) := by rw [zpow_natCast]
  have hex : ∀ d : ℕ, (2 : ℝ) ^ (-(N : ℤ)) ≤ x → x < (2 : ℝ) ^ (-(N : ℤ) + (d : ℤ)) →
      ∃ p : ℤ, (2 : ℝ) ^ p ≤ x ∧ x < (2 : ℝ) ^ (p + 1) := by
    intro d
    induction d with
    | zero =>
      intro h1 h2
      rw [Nat.cast_zero, add_zero] at h2
      linarith
    | succ d ih =>
      intro h1 h2
      by_cases hmid : (2 : ℝ) ^ (-(N : ℤ) + (d : ℤ)) ≤ x
      · exact ⟨-(N : ℤ) + (d : ℤ), hmid, by
          simpa [Nat.cast_add, add_assoc] using h2⟩
      · push_neg at hmid
        exact ih h1 hmid
  exact hex (N + M) hlow (by
    have heq : -(N : ℤ) + ((N + M : ℕ) : ℤ) = (M : ℤ) := by omega
    rw [heq]
    exact hhigh)

private lemma eq_of_abs_le_div {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ q : ℕ, 0 < q → |a| ≤ c / (q : ℝ)) : a = 0 := by
  by_contra hne
  have ha : 0 < |a| := abs_pos.mpr hne
  obtain ⟨q, hq⟩ := exists_nat_gt (c / |a|)
  have hqpos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    have : 0 ≤ c / |a| := div_nonneg hc (le_of_lt ha)
    simp at hq
    linarith
  have h1 : |a| ≤ c / (q : ℝ) := h q hqpos
  have h2 : c < |a| * (q : ℝ) := (div_lt_iff₀ ha).mp hq |> fun ht => by linarith
  have h3 : |a| * (q : ℝ) ≤ c := (le_div_iff₀ (Nat.cast_pos.mpr hqpos)).mp h1
  linarith

/-- Multiplicativity `log₂(x * y) = log₂ x + log₂ y` on `(0, ∞)`. -/
theorem log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  suffices h : log2 (x * y) - (log2 x + log2 y) = 0 by linarith
  apply eq_of_abs_le_div (c := 2) (by norm_num)
  intro q hq
  obtain ⟨p₁, hx1, hx2⟩ := exists_zpow_bracket (pow_pos hx q)
  obtain ⟨p₂, hy1, hy2⟩ := exists_zpow_bracket (pow_pos hy q)
  have hxy1 : (2 : ℝ) ^ (p₁ + p₂) ≤ (x * y) ^ q := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]
    exact mul_le_mul hx1 hy1 (two_zpow_nonneg p₂) (pow_nonneg (le_of_lt hx) q)
  have hxy2 : (x * y) ^ q ≤ (2 : ℝ) ^ (p₁ + p₂ + 2) := by
    have hlt : (x * y) ^ q < (2 : ℝ) ^ (p₁ + 1) * (2 : ℝ) ^ (p₂ + 1) := by
      rw [mul_pow]
      exact mul_lt_mul'' hx2 hy2 (pow_nonneg (le_of_lt hx) q) (pow_nonneg (le_of_lt hy) q)
    have heq : (2 : ℝ) ^ (p₁ + 1) * (2 : ℝ) ^ (p₂ + 1) = (2 : ℝ) ^ (p₁ + p₂ + 2) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    exact le_of_lt (heq ▸ hlt)
  have hlx1 : (p₁ : ℝ) / q ≤ log2 x := div_le_log2_of_zpow_le hx hq hx1
  have hlx2 : log2 x ≤ ((p₁ + 1 : ℤ) : ℝ) / q := log2_le_div_of_le_zpow hx hq (le_of_lt hx2)
  have hly1 : (p₂ : ℝ) / q ≤ log2 y := div_le_log2_of_zpow_le hy hq hy1
  have hly2 : log2 y ≤ ((p₂ + 1 : ℤ) : ℝ) / q := log2_le_div_of_le_zpow hy hq (le_of_lt hy2)
  have hlxy1 : ((p₁ + p₂ : ℤ) : ℝ) / q ≤ log2 (x * y) :=
    div_le_log2_of_zpow_le (mul_pos hx hy) hq hxy1
  have hlxy2 : log2 (x * y) ≤ ((p₁ + p₂ + 2 : ℤ) : ℝ) / q :=
    log2_le_div_of_le_zpow (mul_pos hx hy) hq hxy2
  push_cast at hlx2 hly2 hlxy1 hlxy2
  rw [abs_le]
  constructor
  · have : ((p₁ + p₂ : ℝ) / q) - ((p₁ + 1 : ℝ) / q + (p₂ + 1 : ℝ) / q) = -(2 / (q : ℝ)) := by
      ring
    linarith
  · have : ((p₁ + p₂ + 2 : ℝ) / q) - ((p₁ : ℝ) / q + (p₂ : ℝ) / q) = 2 / (q : ℝ) := by
      ring
    linarith

/-- Characterization / uniqueness of `log2`: any monotone homomorphism `(ℝ_{>0}, *) → (ℝ, +)`
sending `2 ↦ 1` agrees with `log2` on all of `(0, ∞)`. -/
theorem log2_unique (f : ℝ → ℝ)
    (hmono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f x ≤ f y)
    (hmul : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (x * y) = f x + f y)
    (htwo : f 2 = 1) : ∀ ⦃x : ℝ⦄, 0 < x → f x = log2 x := by
  have hone : f 1 = 0 := by
    have := hmul (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    simp at this
    exact this
  have hpow : ∀ (x : ℝ), 0 < x → ∀ n : ℕ, f (x ^ n) = (n : ℝ) * f x := by
    intro x hx n
    induction n with
    | zero => simp [hone]
    | succ k ih =>
      rw [pow_succ, hmul (pow_pos hx k) hx, ih]
      push_cast; ring
  have hzpow2 : ∀ z : ℤ, f ((2 : ℝ) ^ z) = (z : ℝ) := by
    intro z
    cases z with
    | ofNat n =>
      change f ((2 : ℝ) ^ (n : ℤ)) = ((n : ℤ) : ℝ)
      rw [zpow_natCast, hpow 2 (by norm_num) n, htwo, mul_one, Int.cast_natCast]
    | negSucc n =>
      have hprod : f ((2 : ℝ) ^ Int.negSucc n * (2 : ℝ) ^ (n + 1)) = f 1 := by
        congr 1
        rw [zpow_negSucc, inv_mul_cancel₀ (by positivity)]
      rw [hmul (two_zpow_pos (Int.negSucc n)) (by positivity),
        hpow 2 (by norm_num) (n + 1), htwo, mul_one, hone] at hprod
      push_cast at hprod ⊢
      linarith
  intro x hx
  suffices h : f x - log2 x = 0 by linarith
  apply eq_of_abs_le_div (c := 1) (by norm_num)
  intro q hq
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨p, hx1, hx2⟩ := exists_zpow_bracket (pow_pos hx q)
  have hf1 : (p : ℝ) / q ≤ f x := by
    rw [div_le_iff₀ hqpos, mul_comm, ← hpow x hx q, ← hzpow2 p]
    exact hmono (two_zpow_pos p) hx1
  have hf2 : f x ≤ ((p + 1 : ℤ) : ℝ) / q := by
    rw [le_div_iff₀ hqpos, mul_comm, ← hpow x hx q, ← hzpow2 (p + 1)]
    exact hmono (pow_pos hx q) (le_of_lt hx2)
  have hl1 : (p : ℝ) / q ≤ log2 x := div_le_log2_of_zpow_le hx hq hx1
  have hl2 : log2 x ≤ ((p + 1 : ℤ) : ℝ) / q := log2_le_div_of_le_zpow hx hq (le_of_lt hx2)
  push_cast at hf2 hl2
  rw [abs_le]
  constructor
  · have : (p : ℝ) / q - (p + 1 : ℝ) / q = -(1 / (q : ℝ)) := by ring
    linarith
  · have : (p + 1 : ℝ) / q - (p : ℝ) / q = 1 / (q : ℝ) := by ring
    linarith

lemma log2_le_zpow_iff {x : ℝ} (hx : 0 < x) (z : ℤ) :
    log2 x ≤ (z : ℝ) ↔ x ≤ (2 : ℝ) ^ z := by
  constructor
  · intro h
    by_contra hgt
    push_neg at hgt
    have hratio : 1 < x / (2 : ℝ) ^ z := (one_lt_div (two_zpow_pos z)).mpr hgt
    set ε := x / (2 : ℝ) ^ z - 1
    have hε : 0 < ε := by linarith
    obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
    have hqpos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0
      have : 0 < 1 / ε := by positivity
      simp at hq; linarith
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * ε ≤ (1 + ε) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have hkε : 0 ≤ (k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hε)
        have h1le : 1 ≤ (1 + ε) ^ k := by linarith
        push_cast
        nlinarith
    have htwo_le : (2 : ℝ) ≤ (x / (2 : ℝ) ^ z) ^ q := by
      have h1 : 1 < (q : ℝ) * ε := (div_lt_iff₀ hε).mp hq |> fun ht => by linarith
      have h2 : 1 + (q : ℝ) * ε ≤ (1 + ε) ^ q := hbern q
      have h3 : 1 + ε = x / (2 : ℝ) ^ z := by ring
      rw [h3] at h2
      linarith
    have hpow : (2 : ℝ) ^ (z * (q : ℤ) + 1) ≤ x ^ q := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_mul, zpow_natCast]
      rw [div_pow] at htwo_le
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ z) ^ q := pow_pos (two_zpow_pos z) q
      have := (le_div_iff₀ hpos).mp htwo_le
      linarith
    have hlog := div_le_log2_of_zpow_le hx hqpos hpow
    have hqreal : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
    have hlt : (z : ℝ) < ((z * (q : ℤ) + 1 : ℤ) : ℝ) / (q : ℝ) := by
      rw [lt_div_iff₀ hqreal]
      push_cast; linarith
    linarith
  · intro h
    calc log2 x ≤ log2 ((2 : ℝ) ^ z) := log2_mono hx h
      _ = (z : ℝ) := log2_two_zpow z

/-! ### `ZMod 2` and Finite-Dimensional Utilities -/

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x <;> simp

lemma zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  fin_cases x <;> fin_cases y <;> simp [zmod2_add_self]

lemma card_eq_two_pow_finrank (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  let b := Module.finBasis (ZMod 2) V
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-! ### Section 1: Exact `E = ∞` Model, Frequencies, and Projective Level-Invariance -/

/-- Frequencies `k ∈ ℕ₀^s` represented via their binary expansions as finitely supported
`ZMod 2`-valued sequences per coordinate. Addition is bitwise XOR `⊕`. -/
abbrev Freq (s : ℕ) := Fin s → (ℕ →₀ ZMod 2)

/-- Maximum 1-indexed active bit position `max_j ⌈κ_j⌉` of a frequency `k`. -/
def freqHeight {s : ℕ} (k : Freq s) : ℕ :=
  Finset.univ.sup fun j : Fin s => (k j).support.sup (fun l => l + 1)

/-- Maximum active bit height across a finite set `V` of frequencies. -/
def finsetHeight {s : ℕ} (V : Finset (Freq s)) : ℕ :=
  V.sup freqHeight

lemma lt_freqHeight_of_ne_zero {s : ℕ} {k : Freq s} {j : Fin s} {l : ℕ}
    (h : k j l ≠ 0) : l < freqHeight k := by
  have hmem : l ∈ (k j).support := Finsupp.mem_support_iff.mpr h
  have h1 : l + 1 ≤ (k j).support.sup (fun n => n + 1) :=
    Finset.le_sup (f := fun n => n + 1) hmem
  have h2 : (k j).support.sup (fun n => n + 1) ≤ freqHeight k :=
    Finset.le_sup (f := fun j' : Fin s => (k j').support.sup (fun n => n + 1)) (Finset.mem_univ j)
  omega

lemma apply_eq_zero_of_freqHeight_le {s : ℕ} {k : Freq s} {L : ℕ}
    (hL : freqHeight k ≤ L) (j : Fin s) {l : ℕ} (hl : L ≤ l) : k j l = 0 := by
  by_contra hne
  have := lt_freqHeight_of_ne_zero hne
  omega

lemma apply_eq_zero_of_finsetHeight_le {s : ℕ} {V : Finset (Freq s)} {L : ℕ}
    (hL : finsetHeight V ≤ L) {k : Freq s} (hk : k ∈ V) (j : Fin s) {l : ℕ}
    (hl : L ≤ l) : k j l = 0 := by
  apply apply_eq_zero_of_freqHeight_le _ j hl
  exact le_trans (Finset.le_sup (f := freqHeight) hk) hL

/-- The collection `𝒱_r = {V ⊂ ℕ_*^s : |V| = rank_{𝔽₂}(V) = r}` of rank-`r` frequency sets. -/
def IsValidFreqSet {s : ℕ} (r : ℕ) (V : Finset (Freq s)) : Prop :=
  (∀ k ∈ V, k ≠ 0) ∧ V.card = r ∧ LinearIndependent (ZMod 2) (fun k : V => (k : Freq s))

/-- Exact equivalence with the literal cardinality-and-rank formulation `|V| = rank(V) = r`. -/
theorem isValidFreqSet_iff_card_and_finrank {s r : ℕ} {V : Finset (Freq s)} :
    IsValidFreqSet r V ↔
      V.card = r ∧ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (V : Set (Freq s))) = r := by
  constructor
  · rintro ⟨_, hcard, hli⟩
    refine ⟨hcard, ?_⟩
    have hspan : Set.range (fun k : V => (k : Freq s)) = (V : Set (Freq s)) := by
      ext x; simp
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, hcard]
  · rintro ⟨hcard, hrank⟩
    have hli : LinearIndependent (ZMod 2) (fun k : V => (k : Freq s)) := by
      rw [linearIndependent_iff_card_eq_finrank_span]
      have hspan : Set.range (fun k : V => (k : Freq s)) = (V : Set (Freq s)) := by
        ext x; simp
      rw [hspan, Set.finrank, Fintype.card_coe, hcard, hrank]
    refine ⟨?_, hcard, hli⟩
    intro k hk
    exact hli.ne_zero ⟨k, hk⟩

/-- Predicate that `M ∈ 𝔽₂^{L × m}` is unit lower-triangular on its top `m` rows
(1s on the diagonal `i = c`, 0s strictly above `i < c`, free bits strictly below `c < i`,
including all `m` entries of every row `i ≥ m`). -/
def IsUnitLowerTri {L m : ℕ} (M : Matrix (Fin L) (Fin m) (ZMod 2)) : Prop :=
  (∀ (i : Fin L) (c : Fin m), i.val = c.val → M i c = 1) ∧
  (∀ (i : Fin L) (c : Fin m), i.val < c.val → M i c = 0)

instance instDecidableIsUnitLowerTri {L m : ℕ} (M : Matrix (Fin L) (Fin m) (ZMod 2)) :
    Decidable (IsUnitLowerTri M) := by
  unfold IsUnitLowerTri
  infer_instance

/-- Finite-level `L × m` unit lower-triangular linear scrambler over `𝔽₂`. -/
abbrev Scrambler (L m : ℕ) := { M : Matrix (Fin L) (Fin m) (ZMod 2) // IsUnitLowerTri M }

/-- Free strictly lower-triangular positions in an `L × m` scrambler. -/
abbrev FreePos (L m : ℕ) := { p : Fin L × Fin m // p.2.val < p.1.val }

/-- Explicit bijection between `Scrambler L m` and assignments to its strictly lower-triangular
entries `FreePos L m → ZMod 2`. -/
def scramblerEquivFree (L m : ℕ) : Scrambler L m ≃ (FreePos L m → ZMod 2) where
  toFun M p := M.1 p.1.1 p.1.2
  invFun f :=
    ⟨Matrix.of fun i c =>
      if h : c.val < i.val then f ⟨(i, c), h⟩
      else if i.val = c.val then 1 else 0,
     ⟨fun i c heq => by simp [Matrix.of_apply, heq],
      fun i c hlt => by
        have h1 : ¬ c.val < i.val := by omega
        have h2 : i.val ≠ c.val := by omega
        simp [Matrix.of_apply, h1, h2]⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i c
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · exact (M.2.1 i c h2).symm
    · exact (M.2.2 i c (by omega)).symm
  right_inv f := by
    funext ⟨⟨i, c⟩, h⟩
    simp [Matrix.of_apply, h]

lemma card_scrambler (L m : ℕ) :
    Fintype.card (Scrambler L m) = 2 ^ Fintype.card (FreePos L m) := by
  rw [Fintype.card_congr (scramblerEquivFree L m), Fintype.card_fun, ZMod.card]

lemma card_scrambler_pos (L m : ℕ) : 0 < Fintype.card (Scrambler L m) := by
  rw [card_scrambler]
  positivity

/-- Restrict a level-`L₂` scrambler to its top `L₁` rows (`L₁ ≤ L₂`). -/
def restrictScrambler {L₁ L₂ m : ℕ} (h : L₁ ≤ L₂) (M : Scrambler L₂ m) : Scrambler L₁ m :=
  ⟨Matrix.of fun i c => M.1 (Fin.castLE h i) c,
   ⟨fun i c heq => M.2.1 (Fin.castLE h i) c heq,
    fun i c hlt => M.2.2 (Fin.castLE h i) c hlt⟩⟩

/-- Projective fiber splitting: for `m ≤ L₁ ≤ L₂`, a level-`L₂` scrambler is canonically
equivalent to its level-`L₁` restriction together with `(L₂ - L₁) × m` completely free bits. -/
def scramblerSplit {L₁ L₂ m : ℕ} (hm : m ≤ L₁) (h : L₁ ≤ L₂) :
    Scrambler L₂ m ≃ Scrambler L₁ m × (Fin (L₂ - L₁) → Fin m → ZMod 2) where
  toFun M :=
    (restrictScrambler h M, fun r c => M.1 ⟨L₁ + r.val, by omega⟩ c)
  invFun p :=
    ⟨Matrix.of fun i c =>
      if hi : i.val < L₁ then p.1.1 ⟨i.val, hi⟩ c
      else p.2 ⟨i.val - L₁, by omega⟩ c,
     ⟨fun i c heq => by
        have hi : i.val < L₁ := by omega
        simp only [Matrix.of_apply, dif_pos hi]
        exact p.1.2.1 ⟨i.val, hi⟩ c heq,
      fun i c hlt => by
        have hi : i.val < L₁ := by omega
        simp only [Matrix.of_apply, dif_pos hi]
        exact p.1.2.2 ⟨i.val, hi⟩ c hlt⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i c
    simp only [Matrix.of_apply, restrictScrambler]
    split_ifs with hi
    · rfl
    · have hidx : (⟨L₁ + (i.val - L₁), by omega⟩ : Fin L₂) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
  right_inv p := by
    rcases p with ⟨M₁, R⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i c
      simp [restrictScrambler, Matrix.of_apply]
    · funext r c
      have hnot : ¬ (L₁ + r.val < L₁) := by omega
      simp only [Matrix.of_apply, dif_neg hnot]
      have hidx : (⟨L₁ + r.val - L₁, by omega⟩ : Fin (L₂ - L₁)) = r := Fin.ext (by dsimp; omega)
      rw [hidx]

/-- Coordinatewise `ZMod 2`-linear evaluation of a frequency `k` against scrambled matrices
`C_j = M_j * G_j` truncated at level `L`. -/
def evalFreqAtLinear {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) : Freq s →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun k := ∑ j : Fin s, (fun i : Fin L => k j i.val) ᵥ* ((M j).1 * G j)
  map_add' k₁ k₂ := by
    ext c
    simp only [Pi.add_apply, Finset.sum_apply, Matrix.vecMul, dotProduct, Finsupp.add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' a k := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply, Matrix.vecMul,
      dotProduct, Finsupp.smul_apply, mul_assoc, Finset.mul_sum]

/-- Evaluation of a frequency `k` at level `L`: `Z(k) = 1` iff `evalFreqAt G M k = 0`. -/
def evalFreqAt {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) (k : Freq s) : Fin m → ZMod 2 :=
  evalFreqAtLinear G M k

/-- The event `{Z(k) = 1 for all k ∈ V}` at level `L`. -/
def AllSurviveAt {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) (V : Finset (Freq s)) : Prop :=
  ∀ k ∈ V, evalFreqAt G M k = 0

instance instDecidableAllSurviveAt {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) (V : Finset (Freq s)) :
    Decidable (AllSurviveAt G M V) := by
  unfold AllSurviveAt
  infer_instance

lemma allSurviveAt_iff_span_le_ker {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) (V : Finset (Freq s)) :
    AllSurviveAt G M V ↔
      Submodule.span (ZMod 2) (V : Set (Freq s)) ≤ LinearMap.ker (evalFreqAtLinear G M) := by
  rw [Submodule.span_le]
  rfl

lemma allSurviveAt_of_span_eq {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L m) {V₁ V₂ : Finset (Freq s)}
    (hspan : Submodule.span (ZMod 2) (V₁ : Set (Freq s)) =
             Submodule.span (ZMod 2) (V₂ : Set (Freq s))) :
    AllSurviveAt G M V₁ ↔ AllSurviveAt G M V₂ := by
  rw [allSurviveAt_iff_span_le_ker, allSurviveAt_iff_span_le_ker, hspan]

lemma evalFreqAt_restrict {s m L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L₂ m) {k : Freq s} (hk : freqHeight k ≤ L₁) :
    evalFreqAt G (fun j => restrictScrambler h (M j)) k = evalFreqAt G M k := by
  ext c
  simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE h)) (Finset.subset_univ _)]
  · rw [Finset.sum_image (by intro a _ b _ hab; exact Fin.castLE_injective h hab)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, restrictScrambler, Matrix.of_apply, Fin.val_castLE]
  · intro i _ hi
    have hge : L₁ ≤ i.val := by
      by_contra hlt
      push_neg at hlt
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩
    rw [apply_eq_zero_of_freqHeight_le hk j hge, zero_mul]

lemma allSurviveAt_restrict {s m L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (M : Fin s → Scrambler L₂ m) {V : Finset (Freq s)} (hV : finsetHeight V ≤ L₁) :
    AllSurviveAt G (fun j => restrictScrambler h (M j)) V ↔ AllSurviveAt G M V := by
  constructor <;> intro hS k hk
  · rw [← evalFreqAt_restrict h G M (le_trans (Finset.le_sup (f := freqHeight) hk) hV)]
    exact hS k hk
  · rw [evalFreqAt_restrict h G M (le_trans (Finset.le_sup (f := freqHeight) hk) hV)]
    exact hS k hk

/-- Finite-level survival probability `ℙ(Z(k) = 1 ∀ k ∈ V)` at precision level `L`. -/
noncomputable def survivalProbAt {s m : ℕ} (L : ℕ)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (V : Finset (Freq s)) : ℝ :=
  ((Finset.univ.filter (fun M : Fin s → Scrambler L m => AllSurviveAt G M V)).card : ℝ) /
    (Fintype.card (Fin s → Scrambler L m) : ℝ)

/-- Exact `E = ∞` survival probability `ℙ(Z(k) = 1 ∀ k ∈ V)`, evaluated at canonical level
`max m (finsetHeight V)`. Projective invariance (`survivalProbAt_eq_of_le`) proves it equals
`survivalProbAt L G V` for every `L ≥ max m (finsetHeight V)`. -/
noncomputable def survivalProb {s m : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (V : Finset (Freq s)) : ℝ :=
  survivalProbAt (max m (finsetHeight V)) G V

/-- Projective level-invariance: for any `m ≤ L₁ ≤ L₂` with `finsetHeight V ≤ L₁`,
`survivalProbAt L₂ G V = survivalProbAt L₁ G V`. -/
theorem survivalProbAt_eq_of_le {s m L₁ L₂ : ℕ} (hm : m ≤ L₁) (h : L₁ ≤ L₂)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (V : Finset (Freq s))
    (hV : finsetHeight V ≤ L₁) :
    survivalProbAt L₂ G V = survivalProbAt L₁ G V := by
  unfold survivalProbAt
  let e : (Fin s → Scrambler L₂ m) ≃
      (Fin s → Scrambler L₁ m) × (Fin s → Fin (L₂ - L₁) → Fin m → ZMod 2) :=
    (Equiv.piCongrRight fun _ => scramblerSplit hm h).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hcard_tot :
      Fintype.card (Fin s → Scrambler L₂ m) =
        Fintype.card (Fin s → Scrambler L₁ m) *
          Fintype.card (Fin s → Fin (L₂ - L₁) → Fin m → ZMod 2) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcard_filt :
      (Finset.univ.filter (fun M : Fin s → Scrambler L₂ m => AllSurviveAt G M V)).card =
        (Finset.univ.filter (fun M₁ : Fin s → Scrambler L₁ m => AllSurviveAt G M₁ V)).card *
          Fintype.card (Fin s → Fin (L₂ - L₁) → Fin m → ZMod 2) := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨M, hM⟩ =>
          (⟨(e M).1, (allSurviveAt_restrict h G M hV).mpr hM⟩, (e M).2)
        invFun := fun ⟨⟨M₁, hM₁⟩, R⟩ =>
          ⟨e.symm (M₁, R), by
            have hfst : (fun j => restrictScrambler h (e.symm (M₁, R) j)) = M₁ := by
              funext j
              exact congrFun (congrArg Prod.fst (e.apply_symm_apply (M₁, R))) j
            exact (allSurviveAt_restrict h G (e.symm (M₁, R)) hV).mp (hfst.symm ▸ hM₁)⟩
        left_inv := fun ⟨M, _⟩ => by
          apply Subtype.ext
          exact e.symm_apply_apply M
        right_inv := fun ⟨⟨M₁, _⟩, R⟩ => by
          dsimp only
          rw [Prod.mk.injEq]
          exact ⟨Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (M₁, R))),
                 congrArg Prod.snd (e.apply_symm_apply (M₁, R))⟩ }
  have hpos : (0 : ℝ) < (Fintype.card (Fin s → Fin (L₂ - L₁) → Fin m → ZMod 2) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [hcard_filt, hcard_tot, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (ne_of_gt hpos)

theorem survivalProbAt_eq_survivalProb {s m L : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (V : Finset (Freq s))
    (hmL : m ≤ L) (hVL : finsetHeight V ≤ L) :
    survivalProbAt L G V = survivalProb G V :=
  survivalProbAt_eq_of_le (le_max_left m _) (max_le hmL hVL) G V (le_max_right m _)

theorem survivalProb_eq_of_span_eq {s m : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {V₁ V₂ : Finset (Freq s)}
    (hspan : Submodule.span (ZMod 2) (V₁ : Set (Freq s)) =
             Submodule.span (ZMod 2) (V₂ : Set (Freq s))) :
    survivalProb G V₁ = survivalProb G V₂ := by
  let L := max m (max (finsetHeight V₁) (finsetHeight V₂))
  have h1 : survivalProbAt L G V₁ = survivalProb G V₁ :=
    survivalProbAt_eq_survivalProb G V₁ (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 : survivalProbAt L G V₂ = survivalProb G V₂ :=
    survivalProbAt_eq_survivalProb G V₂ (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [← h1, ← h2]
  unfold survivalProbAt
  have hfilt :
      Finset.univ.filter (fun M : Fin s → Scrambler L m => AllSurviveAt G M V₁) =
        Finset.univ.filter (fun M : Fin s → Scrambler L m => AllSurviveAt G M V₂) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact allSurviveAt_of_span_eq G M hspan
  rw [hfilt]

lemma survivalProbAt_nonneg {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (V : Finset (Freq s)) : 0 ≤ survivalProbAt L G V := by
  unfold survivalProbAt
  positivity

lemma survivalProb_nonneg {s m : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (V : Finset (Freq s)) : 0 ≤ survivalProb G V :=
  survivalProbAt_nonneg G V

lemma survivalProbAt_le_one {s m L : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (V : Finset (Freq s)) : survivalProbAt L G V ≤ 1 := by
  unfold survivalProbAt
  have hpos : (0 : ℝ) < (Fintype.card (Fin s → Scrambler L m) : ℝ) := by
    rw [Fintype.card_fun]
    exact Nat.cast_pos.mpr (pow_pos (card_scrambler_pos L m) _)
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le _ _)

lemma survivalProb_le_one {s m : ℕ} (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (V : Finset (Freq s)) : survivalProb G V ≤ 1 :=
  survivalProbAt_le_one G V

/-- The `r`-way rank deficiency `R_{m,r} = m*r + sup_{V ∈ 𝒱_r, ℙ(V) > 0} log₂ ℙ(Z(k) = 1 ∀ k ∈ V)`.
Restricting the supremum to `{V ∈ 𝒱_r | 0 < survivalProb G V}` encodes `log₂ 0 = -∞` faithfully
and avoids any `log₂ 0 = 0` junk value. -/
noncomputable def rankDeficiency {s m : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (r : ℕ) : ℝ :=
  (m * r : ℝ) +
    sSup { x : ℝ | ∃ V : Finset (Freq s),
      IsValidFreqSet r V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) }

/-- Explicit high-bit witness `V₀ = {e_{0, m+i} | i < r}` proving that the supremum set in
`rankDeficiency` is ALWAYS nonempty (even for singular generating matrices!) when `1 ≤ s`. -/
lemma exists_valid_pos_survivalProb {s m r : ℕ} (hs : 1 ≤ s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    ∃ V : Finset (Freq s), IsValidFreqSet r V ∧ 0 < survivalProb G V := by
  let j₀ : Fin s := ⟨0, hs⟩
  let vec : Fin r → Freq s := fun i => Pi.single j₀ (Finsupp.single (m + i.val) 1)
  have hinj : Function.Injective vec := by
    intro a b hab
    have h1 : vec a j₀ (m + a.val) = vec b j₀ (m + a.val) := by rw [hab]
    simp only [vec, Pi.single_eq_same, Finsupp.single_eq_same, Finsupp.single_apply] at h1
    by_contra hne
    have hne' : m + b.val ≠ m + a.val := by omega
    rw [if_neg hne'] at h1
    exact one_ne_zero h1
  have hli : LinearIndependent (ZMod 2) vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : (∑ x : Fin r, c x • vec x) j₀ (m + i.val) = 0 := by rw [hc]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_finset_sum,
      Finsupp.coe_smul, Pi.single_apply, vec] at h1
    simp only [↓reduceIte, Finsupp.single_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro x _ hxi
      have hne : m + x.val ≠ m + i.val := by
        intro heq
        exact hxi (Fin.ext (by omega))
      rw [if_neg hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let V : Finset (Freq s) := Finset.univ.image vec
  refine ⟨V, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      exact hli.ne_zero i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · have heq : (fun k : V => (k : Freq s)) = vec ∘ (Equiv.ofBijective
          (fun i : Fin r => (⟨vec i, Finset.mem_image_of_mem vec (Finset.mem_univ i)⟩ : V))
          ⟨fun a b h => hinj (congrArg Subtype.val h),
           fun ⟨k, hk⟩ => by
             rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
             exact ⟨i, rfl⟩⟩).symm := by
        funext ⟨k, hk⟩
        rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
        simp
      rw [heq]
      exact hli.comp _ (Equiv.injective _)
  · have hV : finsetHeight V ≤ m + r := by
      apply Finset.sup_le
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      apply Finset.sup_le
      intro j _
      apply Finset.sup_le
      intro l hl
      rw [Finsupp.mem_support_iff] at hl
      by_cases hj : j = j₀
      · subst hj
        simp only [vec, Pi.single_eq_same, Finsupp.single_apply] at hl
        split_ifs at hl with hlm
        · omega
        · exact absurd rfl hl
      · simp [vec, Pi.single_eq_of_ne hj] at hl
    rw [← survivalProbAt_eq_survivalProb G V (Nat.le_add_right m r) hV]
    unfold survivalProbAt
    apply div_pos
    · rw [Nat.cast_pos, Finset.card_pos]
      let M₀ : Fin s → Scrambler (m + r) m :=
        fun _ => (scramblerEquivFree (m + r) m).symm (fun _ => 0)
      refine ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      ext c
      simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single (⟨m + i.val, by omega⟩ : Fin (m + r))]
        · have hrow : ((M₀ j₀).1 * G j₀) ⟨m + i.val, by omega⟩ c = 0 := by
            simp only [Matrix.mul_apply, M₀, scramblerEquivFree, Equiv.coe_fn_symm_mk,
              Matrix.of_apply]
            apply Finset.sum_eq_zero
            intro b _
            have hlt : b.val < m + i.val := by omega
            simp [hlt]
          rw [hrow, mul_zero]
        · intro a _ ha
          have hne : m + i.val ≠ a.val := fun h => ha (Fin.ext h.symm)
          simp only [vec, Pi.single_eq_same, Finsupp.single_apply, if_neg hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj
        simp [vec, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Fintype.card_fun]
      exact Nat.cast_pos.mpr (pow_pos (card_scrambler_pos (m + r) m) _)

lemma rankDeficiency_set_bddAbove {s m r : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    BddAbove { x : ℝ | ∃ V : Finset (Freq s),
      IsValidFreqSet r V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) } := by
  refine ⟨0, ?_⟩
  rintro x ⟨V, _, hpos, rfl⟩
  calc log2 (survivalProb G V)
      ≤ log2 1 := log2_mono hpos (survivalProb_le_one G V)
    _ = 0 := log2_one

lemma le_rankDeficiency_of_valid {s m r : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {V : Finset (Freq s)}
    (hV : IsValidFreqSet r V) {p : ℝ} (hp : 0 < p) (hle : p ≤ survivalProb G V) :
    (m * r : ℝ) + log2 p ≤ rankDeficiency G r := by
  unfold rankDeficiency
  have hpos : 0 < survivalProb G V := lt_of_lt_of_le hp hle
  have h1 : log2 p ≤ sSup _ :=
    le_trans (log2_mono hp hle) (le_csSup (rankDeficiency_set_bddAbove G) ⟨V, hV, hpos, rfl⟩)
  linarith

theorem rankDeficiency_le_int_iff {s m r : ℕ} (hs : 1 ≤ s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (B : ℤ) :
    rankDeficiency G r ≤ (B : ℝ) ↔
      ∀ V : Finset (Freq s), IsValidFreqSet r V →
        survivalProb G V ≤ (2 : ℝ) ^ (B - (m * r : ℤ)) := by
  let S : Set ℝ := { x : ℝ | ∃ V : Finset (Freq s),
      IsValidFreqSet r V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) }
  have hne : S.Nonempty := by
    rcases exists_valid_pos_survivalProb (r := r) hs G with ⟨V, hV, hpos⟩
    exact ⟨log2 (survivalProb G V), V, hV, hpos, rfl⟩
  unfold rankDeficiency
  change (m * r : ℝ) + sSup S ≤ (B : ℝ) ↔ _
  constructor
  · intro hle V hV
    by_cases hpos : 0 < survivalProb G V
    · rw [← log2_le_zpow_iff hpos]
      have h1 : log2 (survivalProb G V) ≤ sSup S :=
        le_csSup (rankDeficiency_set_bddAbove G) ⟨V, hV, hpos, rfl⟩
      push_cast
      linarith
    · have hzero : survivalProb G V = 0 :=
        le_antisymm (not_lt.mp hpos) (survivalProb_nonneg G V)
      rw [hzero]
      exact two_zpow_nonneg _
  · intro hall
    have hsup : sSup S ≤ (B : ℝ) - (m * r : ℝ) := by
      apply csSup_le hne
      rintro x ⟨V, hV, hpos, rfl⟩
      have h1 := (log2_le_zpow_iff hpos (B - (m * r : ℤ))).mpr (hall V hV)
      push_cast at h1
      linarith
    linarith

/-! ### Section 2: Monotonicity in `r`, Case-1 High-Bit Induction, and Exact `s = 1` Theorem -/

lemma zmod2_eq_one_of_isUnit {x : ZMod 2} (hx : IsUnit x) : x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact absurd hx not_isUnit_zero
  · rfl

lemma mul_adjugate_eq_one_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hA : IsUnit A.det) : A * A.adjugate = 1 := by
  rw [Matrix.mul_adjugate, zmod2_eq_one_of_isUnit hA, one_smul]

lemma adjugate_mul_eq_one_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hA : IsUnit A.det) : A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, zmod2_eq_one_of_isUnit hA, one_smul]

lemma vecMul_bijective_of_isUnit_det {m : ℕ} {A : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hA : IsUnit A.det) : Function.Bijective (fun v : Fin m → ZMod 2 => v ᵥ* A) := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    have := congrArg (fun w => w ᵥ* A.adjugate) huv
    simpa [Matrix.vecMul_vecMul, mul_adjugate_eq_one_of_isUnit_det hA] using this
  · intro w
    refine ⟨w ᵥ* A.adjugate, ?_⟩
    simp [Matrix.vecMul_vecMul, adjugate_mul_eq_one_of_isUnit_det hA]

lemma vecMul_eq_zero_of_unitLowerTri {m : ℕ} (M : Scrambler m m) {v : Fin m → ZMod 2}
    (hv : v ᵥ* M.1 = 0) : v = 0 := by
  suffices h : ∀ k : ℕ, ∀ j : Fin m, m - k ≤ j.val → v j = 0 by
    ext j
    exact h m j (by omega)
  intro k
  induction k with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    intro j hj
    by_cases hgt : m - k ≤ j.val
    · exact ih j hgt
    · have hj_eq : j.val = m - (k + 1) := by omega
      have h0 : (v ᵥ* M.1) j = 0 := by rw [hv]; rfl
      simp only [Matrix.vecMul, dotProduct] at h0
      rw [Finset.sum_eq_single j] at h0
      · rw [M.2.1 j j rfl, mul_one] at h0
        exact h0
      · intro i _ hij
        by_cases hlt : i.val < j.val
        · rw [M.2.2 i j hlt, mul_zero]
        · have hbig : m - k ≤ i.val := by
            have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            omega
          rw [ih i hbig, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h

/-- Splitting a single top row `L ≥ m` off a `Scrambler (L + 1) m`. -/
def scramblerSnoc {L m : ℕ} (hm : m ≤ L) :
    Scrambler (L + 1) m ≃ Scrambler L m × (Fin m → ZMod 2) where
  toFun M := (restrictScrambler (Nat.le_succ L) M, fun c => M.1 (Fin.last L) c)
  invFun p :=
    ⟨Matrix.of fun i c =>
      if hi : i.val < L then p.1.1 ⟨i.val, hi⟩ c else p.2 c,
     ⟨fun i c heq => by
        have hi : i.val < L := by omega
        simp only [Matrix.of_apply, dif_pos hi]
        exact p.1.2.1 ⟨i.val, hi⟩ c heq,
      fun i c hlt => by
        have hi : i.val < L := by omega
        simp only [Matrix.of_apply, dif_pos hi]
        exact p.1.2.2 ⟨i.val, hi⟩ c hlt⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i c
    simp only [Matrix.of_apply, restrictScrambler]
    split_ifs with hi
    · rfl
    · have hlast : i = Fin.last L := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hlast]
  right_inv p := by
    rcases p with ⟨M₀, v⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i c
      simp [restrictScrambler, Matrix.of_apply]
    · funext c
      simp [Matrix.of_apply]

/-- Splitting off ONLY row `L` of coordinate `j₀` from `Fin s → Scrambler (L + 1) m`. -/
def splitCoordTopRow {s m L : ℕ} (hm : m ≤ L) (j₀ : Fin s) :
    (Fin s → Scrambler (L + 1) m) ≃
      (({ j : Fin s // j ≠ j₀ } → Scrambler (L + 1) m) × Scrambler L m) × (Fin m → ZMod 2) where
  toFun M :=
    ((fun j => M j.1, (scramblerSnoc hm (M j₀)).1), (scramblerSnoc hm (M j₀)).2)
  invFun p j :=
    if h : j = j₀ then (scramblerSnoc hm).symm (p.1.2, p.2)
    else p.1.1 ⟨j, h⟩
  left_inv M := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨⟨M_rest, M₀⟩, v⟩
    dsimp only
    apply Prod.ext
    · apply Prod.ext
      · funext ⟨j, hj⟩
        simp [hj]
      · simp
    · simp

lemma evalFreqAt_splitCoordTopRow {s m L : ℕ} (hm : m ≤ L) (j₀ : Fin s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (base : ({ j : Fin s // j ≠ j₀ } → Scrambler (L + 1) m) × Scrambler L m)
    (v : Fin m → ZMod 2) (k : Freq s) :
    evalFreqAt G ((splitCoordTopRow hm j₀).symm (base, v)) k =
      (k j₀ L) • (v ᵥ* G j₀) + evalFreqAt G ((splitCoordTopRow hm j₀).symm (base, 0)) k := by
  ext c
  simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (s := Finset.univ) (a := j₀) _ (Finset.mem_univ j₀)]
  have hrest :
      ∑ j ∈ Finset.univ.erase j₀,
          ∑ i : Fin (L + 1), k j i.val *
            (((splitCoordTopRow hm j₀).symm (base, v) j).1 * G j) i c =
      ∑ j ∈ Finset.univ.erase j₀,
          ∑ i : Fin (L + 1), k j i.val *
            (((splitCoordTopRow hm j₀).symm (base, 0) j).1 * G j) i c := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp [splitCoordTopRow, hne]
  rw [hrest]
  suffices h0 :
      ∑ i : Fin (L + 1), k j₀ i.val *
          (((splitCoordTopRow hm j₀).symm (base, v) j₀).1 * G j₀) i c =
      k j₀ L * ∑ b : Fin m, v b * G j₀ b c +
        ∑ i : Fin (L + 1), k j₀ i.val *
          (((splitCoordTopRow hm j₀).symm (base, 0) j₀).1 * G j₀) i c by
    rw [h0]
    ring
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcast :
      ∑ i : Fin L, k j₀ i.castSucc.val *
          (((splitCoordTopRow hm j₀).symm (base, v) j₀).1 * G j₀) i.castSucc c =
      ∑ i : Fin L, k j₀ i.castSucc.val *
          (((splitCoordTopRow hm j₀).symm (base, 0) j₀).1 * G j₀) i.castSucc c := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [Matrix.mul_apply, splitCoordTopRow, Equiv.coe_fn_symm_mk, ↓reduceDIte,
      scramblerSnoc, Matrix.of_apply, Fin.val_castSucc, i.isLt]
  have hlast_v :
      (((splitCoordTopRow hm j₀).symm (base, v) j₀).1 * G j₀) (Fin.last L) c =
        ∑ b : Fin m, v b * G j₀ b c := by
    simp only [Matrix.mul_apply, splitCoordTopRow, Equiv.coe_fn_symm_mk, ↓reduceDIte,
      scramblerSnoc, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  have hlast_0 :
      (((splitCoordTopRow hm j₀).symm (base, 0) j₀).1 * G j₀) (Fin.last L) c = 0 := by
    simp only [Matrix.mul_apply, splitCoordTopRow, Equiv.coe_fn_symm_mk, ↓reduceDIte,
      scramblerSnoc, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [hcast, hlast_v, hlast_0, Fin.val_last, mul_zero, add_zero]
  ring

/-- Monotonicity of rank deficiency in `r`: `R_{m,r} ≤ R_{m,r+1}` for ALL `s ≥ 1` and ALL
generating matrices `G` (singular or nonsingular). -/
theorem rankDeficiency_le_succ {s m r : ℕ} (hs : 1 ≤ s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    rankDeficiency G r ≤ rankDeficiency G (r + 1) := by
  let S : Set ℝ := { x : ℝ | ∃ V : Finset (Freq s),
      IsValidFreqSet r V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) }
  have hne : S.Nonempty := by
    rcases exists_valid_pos_survivalProb (r := r) hs G with ⟨V, hV, hpos⟩
    exact ⟨log2 (survivalProb G V), V, hV, hpos, rfl⟩
  unfold rankDeficiency
  suffices hsup : sSup S ≤ (m : ℝ) +
      sSup { x : ℝ | ∃ V : Finset (Freq s),
        IsValidFreqSet (r + 1) V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) } by
    dsimp only [S] at hsup
    push_cast
    linarith
  apply csSup_le hne
  rintro x ⟨V, hV, hpos, rfl⟩
  let L := max m (finsetHeight V)
  have hmL : m ≤ L := le_max_left m _
  have hVL : finsetHeight V ≤ L := le_max_right m _
  let j₀ : Fin s := ⟨0, hs⟩
  let k_star : Freq s := Pi.single j₀ (Finsupp.single L 1)
  have hk_star_val : k_star j₀ L = 1 := by simp [k_star]
  have hk_star_ne_zero : k_star ≠ 0 := by
    intro h0
    have : k_star j₀ L = 0 := by rw [h0]; rfl
    rw [hk_star_val] at this
    exact one_ne_zero this
  have hk_star_not_mem : k_star ∉ V := by
    intro hmem
    have h0 := apply_eq_zero_of_finsetHeight_le hVL hmem j₀ le_rfl
    rw [hk_star_val] at h0
    exact one_ne_zero h0
  let V' : Finset (Freq s) := insert k_star V
  have hV'_valid : IsValidFreqSet (r + 1) V' := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkV
      · exact hk_star_ne_zero
      · exact hV.1 k hkV
    · rw [Finset.card_insert_of_notMem hk_star_not_mem, hV.2.1]
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_star : c ⟨k_star, Finset.mem_insert_self k_star V⟩ = 0 := by
        have heval : (∑ y : V', c y • (y : Freq s)) j₀ L = 0 := by rw [hc]; rfl
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_finset_sum,
          Finsupp.coe_smul] at heval
        rw [Finset.sum_eq_single (⟨k_star, Finset.mem_insert_self k_star V⟩ : V')] at heval
        · simpa [hk_star_val] using heval
        · intro y _ hy
          have hyV : (y : Freq s) ∈ V := by
            rcases Finset.mem_insert.mp y.2 with heq | hmem
            · exact absurd (Subtype.ext heq) hy
            · exact hmem
          rw [apply_eq_zero_of_finsetHeight_le hVL hyV j₀ le_rfl, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hc_V : ∀ y : V, c ⟨y.1, Finset.mem_insert_of_mem y.2⟩ = 0 := by
        have hsumV : ∑ y : V, c ⟨y.1, Finset.mem_insert_of_mem y.2⟩ • (y : Freq s) = 0 := by
          rw [← hc]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k_star, Finset.mem_insert_self k_star V⟩ : V'))]
          rw [hc_star, zero_smul, zero_add]
          refine Finset.sum_bij (fun (y : V) _ => (⟨y.1, Finset.mem_insert_of_mem y.2⟩ : V')) ?_ ?_ ?_ ?_
          · intro y _
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro heq
            have hval : y.1 = k_star := congrArg Subtype.val heq
            exact hk_star_not_mem (hval ▸ y.2)
          · intro a _ b _ hab
            dsimp only at hab
            exact Subtype.ext (congrArg (Subtype.val : V' → Freq s) hab)
          · intro y hy
            have hyV : (y : Freq s) ∈ V := by
              rcases Finset.mem_insert.mp y.2 with heq | hmem
              · exact absurd (Subtype.ext heq) (Finset.mem_erase.mp hy).1
              · exact hmem
            exact ⟨⟨y.1, hyV⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · intro _ _; rfl
        exact Fintype.linearIndependent_iff.mp hV.2.2 _ hsumV
      intro ⟨k, hk⟩
      rcases Finset.mem_insert.mp hk with rfl | hkV
      · exact hc_star
      · exact hc_V ⟨k, hkV⟩
  have hV'_height : finsetHeight V' ≤ L + 1 := by
    apply Finset.sup_le
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hkV
    · apply Finset.sup_le
      intro j _
      apply Finset.sup_le
      intro l hl
      rw [Finsupp.mem_support_iff] at hl
      by_cases hj : j = j₀
      · subst hj
        simp only [k_star, Pi.single_eq_same, Finsupp.single_apply] at hl
        split_ifs at hl with hlm
        · omega
        · exact absurd rfl hl
      · simp [k_star, Pi.single_eq_of_ne hj] at hl
    · exact le_trans (le_trans (Finset.le_sup (f := freqHeight) hkV) hVL) (Nat.le_succ L)
  have hprob_ineq : (2 : ℝ) ^ (-(m : ℤ)) * survivalProb G V ≤ survivalProb G V' := by
    rw [← survivalProbAt_eq_survivalProb G V (le_trans hmL (Nat.le_succ L))
          (le_trans hVL (Nat.le_succ L)),
        ← survivalProbAt_eq_survivalProb G V' (le_trans hmL (Nat.le_succ L)) hV'_height]
    unfold survivalProbAt
    let e := splitCoordTopRow hmL j₀
    let Base := ({ j : Fin s // j ≠ j₀ } → Scrambler (L + 1) m) × Scrambler L m
    let B : Finset Base :=
      Finset.univ.filter (fun base => AllSurviveAt G (e.symm (base, 0)) V)
    have hV_equiv :
        ∀ (base : Base) (v : Fin m → ZMod 2),
          AllSurviveAt G (e.symm (base, v)) V ↔ AllSurviveAt G (e.symm (base, 0)) V := by
      intro base v
      constructor <;> intro hS k hk
      · have h0 := evalFreqAt_splitCoordTopRow hmL j₀ G base v k
        rw [apply_eq_zero_of_finsetHeight_le hVL hk j₀ le_rfl, zero_smul, zero_add] at h0
        exact h0 ▸ hS k hk
      · have h0 := evalFreqAt_splitCoordTopRow hmL j₀ G base v k
        rw [apply_eq_zero_of_finsetHeight_le hVL hk j₀ le_rfl, zero_smul, zero_add] at h0
        exact h0.symm ▸ hS k hk
    have hcard_V :
        (Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V)).card =
          B.card * 2 ^ m := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      have hcard_vec : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← hcard_vec, ← Fintype.card_prod]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨M, hM⟩ =>
            (⟨(e M).1, by
              have hM' : AllSurviveAt G (e.symm (e M)) V := by simpa using hM
              exact (hV_equiv (e M).1 (e M).2).mp hM'⟩, (e M).2)
          invFun := fun ⟨⟨base, hbase⟩, v⟩ =>
            ⟨e.symm (base, v), (hV_equiv base v).mpr hbase⟩
          left_inv := fun ⟨M, _⟩ => Subtype.ext (e.symm_apply_apply M)
          right_inv := fun ⟨⟨base, _⟩, v⟩ => by
            dsimp only
            rw [Prod.mk.injEq]
            exact ⟨Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (base, v))),
                   congrArg Prod.snd (e.apply_symm_apply (base, v))⟩ }
    have hcard_V' :
        B.card ≤
          (Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V')).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_le_of_injective
        (fun ⟨base, hbase⟩ => ⟨e.symm (base, 0), ?_⟩) ?_
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkV
        · ext c
          simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk,
            Finset.sum_apply, Matrix.vecMul, dotProduct, Pi.zero_apply]
          rw [Finset.sum_eq_single j₀]
          · rw [Finset.sum_eq_single (Fin.last L)]
            · simp only [Matrix.mul_apply, e, splitCoordTopRow, Equiv.coe_fn_symm_mk,
                ↓reduceDIte, scramblerSnoc, Matrix.of_apply, Fin.val_last, lt_self_iff_false,
                Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
            · intro i _ hi
              have hne : L ≠ i.val := fun h => hi (Fin.ext (by dsimp [Fin.last]; omega))
              simp only [k_star, Pi.single_eq_same, Finsupp.single_apply, if_neg hne, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro j _ hj
            simp [k_star, Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact hbase k hkV
      · rintro ⟨b₁, _⟩ ⟨b₂, _⟩ h
        have h1 : e.symm (b₁, 0) = e.symm (b₂, 0) := congrArg Subtype.val h
        have h2 := e.symm.injective h1
        exact Subtype.ext (congrArg Prod.fst h2)
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin s → Scrambler (L + 1) m) : ℝ) := by
      rw [Fintype.card_fun]
      exact Nat.cast_pos.mpr (pow_pos (card_scrambler_pos (L + 1) m) _)
    rw [hcard_V, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hB : (B.card : ℝ) ≤
        ((Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V')).card : ℝ) := by
      exact_mod_cast hcard_V'
    have hmul : (2 : ℝ) ^ (-(m : ℤ)) * (((B.card : ℝ) * (2 : ℝ) ^ m) /
        (Fintype.card (Fin s → Scrambler (L + 1) m) : ℝ)) =
        (B.card : ℝ) / (Fintype.card (Fin s → Scrambler (L + 1) m) : ℝ) := by
      rw [zpow_neg, zpow_natCast]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    rw [hmul]
    exact div_le_div_of_nonneg_right hB (le_of_lt htot_pos)
  have hpos' : 0 < survivalProb G V' :=
    lt_of_lt_of_le (mul_pos (two_zpow_pos (-(m : ℤ))) hpos) hprob_ineq
  have hlog_ineq : -(m : ℝ) + log2 (survivalProb G V) ≤ log2 (survivalProb G V') := by
    calc -(m : ℝ) + log2 (survivalProb G V)
        = ((-(m : ℤ) : ℤ) : ℝ) + log2 (survivalProb G V) := by push_cast; ring
      _ = log2 ((2 : ℝ) ^ (-(m : ℤ))) + log2 (survivalProb G V) := by rw [log2_two_zpow]
      _ = log2 ((2 : ℝ) ^ (-(m : ℤ)) * survivalProb G V) :=
          (log2_mul (two_zpow_pos _) hpos).symm
      _ ≤ log2 (survivalProb G V') :=
          log2_mono (mul_pos (two_zpow_pos _) hpos) hprob_ineq
  have hle_sup : log2 (survivalProb G V') ≤
      sSup { x : ℝ | ∃ W : Finset (Freq s),
        IsValidFreqSet (r + 1) W ∧ 0 < survivalProb G W ∧ x = log2 (survivalProb G W) } :=
    le_csSup (rankDeficiency_set_bddAbove G) ⟨V', hV'_valid, hpos', rfl⟩
  linarith

lemma rankDeficiency_mono {s m : ℕ} (hs : 1 ≤ s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    rankDeficiency G r₁ ≤ rankDeficiency G r₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (rankDeficiency_le_succ hs G)

/-- Pan's Case-1 high-bit inductive reduction: when all generating matrices `G j` are invertible
and `V ∈ 𝒱_{r+1}` contains a frequency with active bit `≥ m`, there exists `V₁ ∈ 𝒱_r` with
`ℙ(V) = 2^{-m} * ℙ(V₁)`. -/
theorem survivalProb_eq_inv_two_pow_mul_of_gt_m {s m r : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (hG : ∀ j, IsUnit (G j).det)
    {V : Finset (Freq s)} (hV : IsValidFreqSet (r + 1) V) (hgt : m < finsetHeight V) :
    ∃ V₁ : Finset (Freq s), IsValidFreqSet r V₁ ∧
      survivalProb G V = (2 : ℝ) ^ (-(m : ℤ)) * survivalProb G V₁ := by
  let L := finsetHeight V - 1
  have hmL : m ≤ L := by omega
  have hVL : finsetHeight V = L + 1 := by omega
  -- Extract `k₀ ∈ V` and `j₀ : Fin s` attaining the maximum bit height `L + 1`
  have hVne : V.Nonempty := Finset.card_pos.mp (by rw [hV.2.1]; omega)
  obtain ⟨k₀, hk₀V, hk₀_eq⟩ := Finset.exists_mem_eq_sup V hVne freqHeight
  have hk₀_h : freqHeight k₀ = L + 1 := by rw [← hk₀_eq]; exact hVL
  have hjsne : (Finset.univ : Finset (Fin s)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : freqHeight k₀ = 0 := by simp [freqHeight, hemp]
    omega
  obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin s)) hjsne
    (fun j : Fin s => (k₀ j).support.sup (fun n => n + 1))
  have hj₀_h : (k₀ j₀).support.sup (fun n => n + 1) = L + 1 := by
    rw [← hj₀_eq]; exact hk₀_h
  have hsupp_ne : (k₀ j₀).support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hj₀_h
  obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := Finset.exists_mem_eq_sup (k₀ j₀).support hsupp_ne (fun n => n + 1)
  have hl₀_val : l₀ = L := by omega
  subst hl₀_val
  have hk₀_bit : k₀ j₀ L = 1 :=
    (zmod2_ne_zero_iff _).mp (Finsupp.mem_support_iff.mp hl₀_mem)
  -- Eliminate bit `(j₀, L)` from all other vectors in `V`
  let elim : Freq s → Freq s := fun k => if k = k₀ then k₀ else k + (k j₀ L) • k₀
  have helim_inj : Set.InjOn elim (V : Set (Freq s)) := by
    intro a ha b hb hab
    dsimp only [elim] at hab
    by_cases ha0 : a = k₀ <;> by_cases hb0 : b = k₀
    · rw [ha0, hb0]
    · simp only [if_pos ha0, if_neg hb0] at hab
      -- `k₀ = b + (b j₀ L) • k₀`, contradicting linear independence of `V`
      let c : V → ZMod 2 := fun y =>
        if y.1 = b then 1 else if y.1 = k₀ then (b j₀ L) + 1 else 0
      have hsum : ∑ y : V, c y • (y : Freq s) = 0 := by
        have hba : (⟨b, hb⟩ : V) ≠ ⟨k₀, hk₀V⟩ := fun h => hb0 (congrArg Subtype.val h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b, hb⟩ : V)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba.symm, Finset.mem_univ (⟨k₀, hk₀V⟩ : V)⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase ⟨b, hb⟩).erase ⟨k₀, hk₀V⟩, c y • (y : Freq s) = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have h1 : y.1 ≠ k₀ := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
          have h2 : y.1 ≠ b := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Subtype.ext h)
          simp [c, h1, h2]
        rw [hrest, add_zero]
        have hcb : c ⟨b, hb⟩ = 1 := by simp [c]
        have hck : c ⟨k₀, hk₀V⟩ = b j₀ L + 1 := by simp [c, Ne.symm hb0]
        rw [hcb, hck, one_smul, add_smul, one_smul, ← add_assoc, ← hab]
        ext j l
        simp [zmod2_add_self]
      have hc0 := Fintype.linearIndependent_iff.mp hV.2.2 c hsum ⟨b, hb⟩
      simp [c] at hc0
    · simp only [if_neg ha0, if_pos hb0] at hab
      let c : V → ZMod 2 := fun y =>
        if y.1 = a then 1 else if y.1 = k₀ then (a j₀ L) + 1 else 0
      have hsum : ∑ y : V, c y • (y : Freq s) = 0 := by
        have hab' : (⟨a, ha⟩ : V) ≠ ⟨k₀, hk₀V⟩ := fun h => ha0 (congrArg Subtype.val h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : V)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab'.symm, Finset.mem_univ (⟨k₀, hk₀V⟩ : V)⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase ⟨a, ha⟩).erase ⟨k₀, hk₀V⟩, c y • (y : Freq s) = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have h1 : y.1 ≠ k₀ := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
          have h2 : y.1 ≠ a := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Subtype.ext h)
          simp [c, h1, h2]
        rw [hrest, add_zero]
        have hca : c ⟨a, ha⟩ = 1 := by simp [c]
        have hck : c ⟨k₀, hk₀V⟩ = a j₀ L + 1 := by simp [c, Ne.symm ha0]
        rw [hca, hck, one_smul, add_smul, one_smul, ← add_assoc, hab]
        ext j l
        simp [zmod2_add_self]
      have hc0 := Fintype.linearIndependent_iff.mp hV.2.2 c hsum ⟨a, ha⟩
      simp [c] at hc0
    · simp only [if_neg ha0, if_neg hb0] at hab
      by_contra hne
      let c : V → ZMod 2 := fun y =>
        if y.1 = a then 1 else if y.1 = b then 1 else if y.1 = k₀ then a j₀ L + b j₀ L else 0
      have hsum : ∑ y : V, c y • (y : Freq s) = 0 := by
        have h1 : (⟨a, ha⟩ : V) ≠ ⟨b, hb⟩ := fun h => hne (congrArg Subtype.val h)
        have h2 : (⟨k₀, hk₀V⟩ : V) ≠ ⟨a, ha⟩ := fun h => ha0 (congrArg Subtype.val h).symm
        have h3 : (⟨k₀, hk₀V⟩ : V) ≠ ⟨b, hb⟩ := fun h => hb0 (congrArg Subtype.val h).symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : V)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ (⟨b, hb⟩ : V)⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ (⟨k₀, hk₀V⟩ : V)⟩⟩)]
        have hrest : ∑ y ∈ ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).erase ⟨k₀, hk₀V⟩,
            c y • (y : Freq s) = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have hk' : y.1 ≠ k₀ := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
          have hb' : y.1 ≠ b := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Subtype.ext h)
          have ha' : y.1 ≠ a := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1 (Subtype.ext h)
          simp [c, ha', hb', hk']
        rw [hrest, add_zero]
        have hca : c ⟨a, ha⟩ = 1 := by simp [c]
        have hcb : c ⟨b, hb⟩ = 1 := by simp [c, Ne.symm hne]
        have hck : c ⟨k₀, hk₀V⟩ = a j₀ L + b j₀ L := by simp [c, Ne.symm ha0, Ne.symm hb0]
        rw [hca, hcb, hck, one_smul, one_smul, add_smul]
        ext j l
        have hjl : (a + (a j₀ L) • k₀) j l = (b + (b j₀ L) • k₀) j l := by rw [hab]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.add_apply,
          Finsupp.smul_apply, Pi.zero_apply, Finsupp.zero_apply] at hjl ⊢
        have hadd := (zmod2_add_eq_zero_iff (a j l + a j₀ L * k₀ j l) (b j l + b j₀ L * k₀ j l)).mpr hjl
        calc a j l + (b j l + (a j₀ L * k₀ j l + b j₀ L * k₀ j l))
            = (a j l + a j₀ L * k₀ j l) + (b j l + b j₀ L * k₀ j l) := by ring
          _ = 0 := hadd
      have hc0 := Fintype.linearIndependent_iff.mp hV.2.2 c hsum ⟨a, ha⟩
      simp [c] at hc0
  let V' : Finset (Freq s) := V.image elim
  have hV'_card : V'.card = r + 1 := by
    rw [Finset.card_image_of_injOn helim_inj, hV.2.1]
  have hk₀V' : k₀ ∈ V' := by
    refine Finset.mem_image.mpr ⟨k₀, hk₀V, ?_⟩
    simp [elim]
  have hspan_eq :
      Submodule.span (ZMod 2) (V' : Set (Freq s)) =
        Submodule.span (ZMod 2) (V : Set (Freq s)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      dsimp only [elim]
      split_ifs
      · exact Submodule.subset_span hk₀V
      · exact Submodule.add_mem _ (Submodule.subset_span hk)
          (Submodule.smul_mem _ _ (Submodule.subset_span hk₀V))
    · rw [Submodule.span_le]
      intro k hk
      by_cases hk0 : k = k₀
      · subst hk0
        exact Submodule.subset_span hk₀V'
      · have hmem : k + (k j₀ L) • k₀ ∈ V' :=
          Finset.mem_image.mpr ⟨k, hk, by simp [elim, hk0]⟩
        have hsum : (k + (k j₀ L) • k₀) + (k j₀ L) • k₀ = k := by
          ext j l
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.add_apply,
            Finsupp.smul_apply]
          rw [add_assoc, zmod2_add_self, add_zero]
        rw [← hsum]
        exact Submodule.add_mem _ (Submodule.subset_span hmem)
          (Submodule.smul_mem _ _ (Submodule.subset_span hk₀V'))
  have hV'_valid : IsValidFreqSet (r + 1) V' := by
    rw [isValidFreqSet_iff_card_and_finrank]
    refine ⟨hV'_card, ?_⟩
    rw [hspan_eq]
    exact (isValidFreqSet_iff_card_and_finrank.mp hV).2
  have hV'_height : finsetHeight V' ≤ L + 1 := by
    apply Finset.sup_le
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    dsimp only [elim]
    split_ifs
    · exact le_of_eq hk₀_h
    · apply Finset.sup_le
      intro j _
      apply Finset.sup_le
      intro l hl
      rw [Finsupp.mem_support_iff] at hl
      by_contra hge
      have hl' : L + 1 ≤ l := by omega
      have h1 : k j l = 0 := apply_eq_zero_of_finsetHeight_le (le_of_eq hVL) hk j hl'
      have h2 : k₀ j l = 0 := apply_eq_zero_of_freqHeight_le (le_of_eq hk₀_h) j hl'
      simp [h1, h2] at hl
  let V₁ : Finset (Freq s) := V'.erase k₀
  have hV₁_valid : IsValidFreqSet r V₁ := by
    refine ⟨fun k hk => hV'_valid.1 k (Finset.mem_of_mem_erase hk), ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hk₀V', hV'_card]
      omega
    · let ι : V₁ → V' := fun y => ⟨y.1, Finset.mem_of_mem_erase y.2⟩
      have hinj : Function.Injective ι := fun a b h =>
        Subtype.ext (show a.1 = b.1 from congrArg (Subtype.val : V' → Freq s) h)
      have hcomp : (fun y : V₁ => (y : Freq s)) = (fun y : V' => (y : Freq s)) ∘ ι := rfl
      rw [hcomp]
      exact hV'_valid.2.2.comp ι hinj
  have hV₁_height : finsetHeight V₁ ≤ L + 1 :=
    le_trans (Finset.sup_mono (Finset.erase_subset k₀ V')) hV'_height
  have hV₁_bit0 : ∀ k ∈ V₁, k j₀ L = 0 := by
    intro k hk
    have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hk) with ⟨u, huV, rfl⟩
    dsimp only [elim] at hk_ne ⊢
    split_ifs at hk_ne ⊢ with hu0
    · exact absurd rfl hk_ne
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.add_apply,
        Finsupp.smul_apply, hk₀_bit, mul_one, zmod2_add_self]
  refine ⟨V₁, hV₁_valid, ?_⟩
  rw [survivalProb_eq_of_span_eq G hspan_eq.symm]
  rw [← survivalProbAt_eq_survivalProb G V' (le_trans hmL (Nat.le_succ L)) hV'_height,
      ← survivalProbAt_eq_survivalProb G V₁ (le_trans hmL (Nat.le_succ L)) hV₁_height]
  unfold survivalProbAt
  let e := splitCoordTopRow hmL j₀
  let Base := ({ j : Fin s // j ≠ j₀ } → Scrambler (L + 1) m) × Scrambler L m
  let B : Finset Base :=
    Finset.univ.filter (fun base => AllSurviveAt G (e.symm (base, 0)) V₁)
  have hV₁_equiv :
      ∀ (base : Base) (v : Fin m → ZMod 2),
        AllSurviveAt G (e.symm (base, v)) V₁ ↔ AllSurviveAt G (e.symm (base, 0)) V₁ := by
    intro base v
    constructor <;> intro hS k hk
    · have h0 := evalFreqAt_splitCoordTopRow hmL j₀ G base v k
      rw [hV₁_bit0 k hk, zero_smul, zero_add] at h0
      exact h0 ▸ hS k hk
    · have h0 := evalFreqAt_splitCoordTopRow hmL j₀ G base v k
      rw [hV₁_bit0 k hk, zero_smul, zero_add] at h0
      exact h0.symm ▸ hS k hk
  have hcard_V₁ :
      (Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V₁)).card =
        B.card * 2 ^ m := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have hcard_vec : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← hcard_vec, ← Fintype.card_prod]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨M, hM⟩ =>
          (⟨(e M).1, by
            have hM' : AllSurviveAt G (e.symm (e M)) V₁ := by simpa using hM
            exact (hV₁_equiv (e M).1 (e M).2).mp hM'⟩, (e M).2)
        invFun := fun ⟨⟨base, hbase⟩, v⟩ =>
          ⟨e.symm (base, v), (hV₁_equiv base v).mpr hbase⟩
        left_inv := fun ⟨M, _⟩ => Subtype.ext (e.symm_apply_apply M)
        right_inv := fun ⟨⟨base, _⟩, v⟩ => by
          dsimp only
          rw [Prod.mk.injEq]
          exact ⟨Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (base, v))),
                 congrArg Prod.snd (e.apply_symm_apply (base, v))⟩ }
  have hcard_V' :
      (Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V')).card =
        B.card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨M, hM⟩ =>
          ⟨(e M).1, by
            have hM1 : AllSurviveAt G (e.symm (e M)) V₁ := by
              intro k hk
              simpa using hM k (Finset.mem_of_mem_erase hk)
            exact (hV₁_equiv (e M).1 (e M).2).mp hM1⟩
        invFun := fun ⟨base, hbase⟩ =>
          let v_sol : Fin m → ZMod 2 := evalFreqAt G (e.symm (base, 0)) k₀ ᵥ* (G j₀).adjugate
          ⟨e.symm (base, v_sol), by
            intro k hk
            by_cases hk0 : k = k₀
            · rw [hk0]
              rw [evalFreqAt_splitCoordTopRow hmL j₀ G base v_sol k₀, hk₀_bit, one_smul]
              have hv_eq : v_sol ᵥ* G j₀ = evalFreqAt G (e.symm (base, 0)) k₀ := by
                simp [v_sol, Matrix.vecMul_vecMul, adjugate_mul_eq_one_of_isUnit_det (hG j₀)]
              rw [hv_eq]
              ext c
              exact zmod2_add_self _
            · exact (hV₁_equiv base v_sol).mpr hbase k (Finset.mem_erase.mpr ⟨hk0, hk⟩)⟩
        left_inv := fun ⟨M, hM⟩ => by
          apply Subtype.ext
          have hM0 : evalFreqAt G (e.symm (e M)) k₀ = 0 := by simpa using hM k₀ hk₀V'
          rw [evalFreqAt_splitCoordTopRow hmL j₀ G (e M).1 (e M).2 k₀, hk₀_bit, one_smul] at hM0
          have hv : (e M).2 ᵥ* G j₀ = evalFreqAt G (e.symm ((e M).1, 0)) k₀ := by
            ext c
            exact (zmod2_add_eq_zero_iff _ _).mp (congrFun hM0 c)
          have hv2 : (e M).2 = evalFreqAt G (e.symm ((e M).1, 0)) k₀ ᵥ* (G j₀).adjugate := by
            rw [← hv, Matrix.vecMul_vecMul, mul_adjugate_eq_one_of_isUnit_det (hG j₀),
              Matrix.vecMul_one]
          change e.symm ((e M).1, _) = M
          rw [← hv2]
          exact e.symm_apply_apply M
        right_inv := fun ⟨base, _⟩ => by
          dsimp only
          apply Subtype.ext
          exact congrArg Prod.fst (e.apply_symm_apply (base, _)) }
  rw [hcard_V', hcard_V₁, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [mul_div_assoc', mul_comm (((2 : ℝ) ^ m)⁻¹), mul_assoc, mul_inv_cancel₀ h2m, mul_one]

/-- General Case-1 inductive lift: for invertible `G`, any monotone integer upper bound `B r`
proved on truncated sets `finsetHeight V ≤ m` automatically lifts to ALL `V ∈ 𝒱_r` (`E = ∞`). -/
theorem survivalProb_le_of_truncated_bound {s m : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (hG : ∀ j, IsUnit (G j).det)
    (B : ℕ → ℤ) (hB0 : 0 ≤ B 0) (hBmono : ∀ r, B r ≤ B (r + 1))
    (htrunc : ∀ r ≥ 1, ∀ V : Finset (Freq s), IsValidFreqSet r V → finsetHeight V ≤ m →
      survivalProb G V ≤ (2 : ℝ) ^ (B r - (m * r : ℤ))) :
    ∀ r : ℕ, ∀ V : Finset (Freq s), IsValidFreqSet r V →
      survivalProb G V ≤ (2 : ℝ) ^ (B r - (m * r : ℤ)) := by
  intro r
  induction r with
  | zero =>
    intro V _
    calc survivalProb G V ≤ 1 := survivalProb_le_one G V
      _ = (2 : ℝ) ^ (0 : ℤ) := by simp
      _ ≤ (2 : ℝ) ^ (B 0 - (m * 0 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
  | succ r ih =>
    intro V hV
    by_cases hle : finsetHeight V ≤ m
    · exact htrunc (r + 1) (by omega) V hV hle
    · push_neg at hle
      obtain ⟨V₁, hV₁, hprob⟩ := survivalProb_eq_inv_two_pow_mul_of_gt_m G hG hV hle
      rw [hprob]
      have h1 := ih V₁ hV₁
      calc (2 : ℝ) ^ (-(m : ℤ)) * survivalProb G V₁
          ≤ (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (B r - (m * r : ℤ)) :=
            mul_le_mul_of_nonneg_left h1 (two_zpow_nonneg _)
        _ = (2 : ℝ) ^ (B r - (m * (r + 1) : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (B (r + 1) - (m * (r + 1) : ℤ)) := by
            apply zpow_le_zpow_right₀ (by norm_num)
            linarith [hBmono r]

/-- Exact `s = 1` characterization: for ANY invertible `G : Fin 1 → Matrix (Fin m) (Fin m) (ZMod 2)`
and ALL `m ≥ 1, r ≥ 1`, the exact `E = ∞` rank deficiency is `R_{m,r}(G) = 0`. -/
theorem exact_rankDeficiency_dim_one {m r : ℕ}
    (G : Fin 1 → Matrix (Fin m) (Fin m) (ZMod 2)) (hG : ∀ j, IsUnit (G j).det) :
    rankDeficiency G r = 0 := by
  have hle : rankDeficiency G r ≤ 0 := by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, rankDeficiency_le_int_iff (by omega) G 0]
    intro V hV
    refine survivalProb_le_of_truncated_bound G hG (fun _ => 0) le_rfl (fun _ => le_rfl) ?_ r V hV
    intro r' hr' W hW hWh
    have hWne : W.Nonempty := Finset.card_pos.mp (by rw [hW.2.1]; omega)
    rcases hWne with ⟨k, hkW⟩
    have hk_ne : k ≠ 0 := hW.1 k hkW
    have hzero : survivalProb G W = 0 := by
      rw [← survivalProbAt_eq_survivalProb G W le_rfl hWh]
      unfold survivalProbAt
      have hemp : Finset.univ.filter (fun M : Fin 1 → Scrambler m m => AllSurviveAt G M W) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro M _ hS
        have h0 := hS k hkW
        simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.sum_univ_one] at h0
        rw [← Matrix.vecMul_vecMul] at h0
        have h1 : (fun i : Fin m => k 0 i.val) ᵥ* (M 0).1 = 0 := by
          have := congrArg (fun w => w ᵥ* (G 0).adjugate) h0
          simpa [Matrix.vecMul_vecMul, Matrix.mul_assoc, mul_adjugate_eq_one_of_isUnit_det (hG 0)] using this
        have h2 := vecMul_eq_zero_of_unitLowerTri (M 0) h1
        apply hk_ne
        ext j l
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        by_cases hl : l < m
        · exact congrFun h2 ⟨l, hl⟩
        · exact apply_eq_zero_of_finsetHeight_le hWh hkW 0 (by omega)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hzero]
    exact two_zpow_nonneg _
  have hge : 0 ≤ rankDeficiency G r := by
    -- Lower bound: high-bit witness `V₀ = {e_{0, m+i} | i < r}` survives with prob `2^{-mr}`
    -- (even simpler: at `r = 0`, `rankDeficiency G 0 = 0`, and `rankDeficiency` is monotone!)
    have h0 : rankDeficiency G 0 = 0 := by
      apply le_antisymm
      · rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, rankDeficiency_le_int_iff (by omega) G 0]
        intro V _
        simpa using survivalProb_le_one G V
      · have hvalid0 : IsValidFreqSet (s := 1) 0 ∅ := by
          refine ⟨by simp, by simp, ?_⟩
          rw [Fintype.linearIndependent_iff]
          intro c _ x
          exact absurd x.2 (Finset.notMem_empty _)
        have hprob0 : survivalProb G (∅ : Finset (Freq 1)) = 1 := by
          have hH : finsetHeight (∅ : Finset (Freq 1)) = 0 := by simp [finsetHeight]
          rw [← survivalProbAt_eq_survivalProb G ∅ le_rfl (by omega)]
          unfold survivalProbAt
          have hall : Finset.univ.filter (fun M : Fin 1 → Scrambler m m => AllSurviveAt G M ∅) =
              Finset.univ := by
            ext M; simp [AllSurviveAt]
          rw [hall, Finset.card_univ]
          have hpos : (Fintype.card (Fin 1 → Scrambler m m) : ℝ) ≠ 0 := by
            rw [Fintype.card_fun]
            exact ne_of_gt (Nat.cast_pos.mpr (pow_pos (card_scrambler_pos m m) _))
          exact div_self hpos
        have := le_rankDeficiency_of_valid G hvalid0 (p := 1) (by norm_num) (le_of_eq hprob0.symm)
        simpa [log2_one] using this
    exact h0 ▸ rankDeficiency_mono (by omega) G (Nat.zero_le r)
  exact le_antisymm hle hge

/-! ### Section 3: Exact `s = 2` Anti-Diagonal Upper Bound via Block-Peeling Induction -/

/-- The `m × m` anti-diagonal matrix `J_m` over `𝔽₂`, `(J_m)_{i,j} = δ_{i.rev, j}`. -/
def antiDiag (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => if i.rev = j then 1 else 0

lemma antiDiag_mul_self (m : ℕ) : antiDiag m * antiDiag m = 1 := by
  ext i k
  simp only [Matrix.mul_apply, antiDiag, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp [Fin.rev_rev]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isUnit_det_antiDiag (m : ℕ) : IsUnit (antiDiag m).det := by
  have h : (antiDiag m).det * (antiDiag m).det = 1 := by
    rw [← Matrix.det_mul, antiDiag_mul_self, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ h

lemma mul_antiDiag_apply {r m : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 2)) (i : Fin r) (k : Fin m) :
    (A * antiDiag m) i k = A i k.rev := by
  simp only [Matrix.mul_apply, antiDiag, Matrix.of_apply]
  rw [Finset.sum_eq_single k.rev]
  · simp [Fin.rev_rev]
  · intro j _ hj
    have hne : j.rev ≠ k := fun h => hj (by rw [← h, Fin.rev_rev])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma antiDiag_mul_apply {m c : ℕ} (A : Matrix (Fin m) (Fin c) (ZMod 2)) (i : Fin m) (k : Fin c) :
    (antiDiag m * A) i k = A i.rev k := by
  simp only [Matrix.mul_apply, antiDiag, Matrix.of_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Predicate that `U ∈ 𝔽₂^{m × m}` is unit upper-triangular. -/
def IsUnitUpperTri {m : ℕ} (U : Matrix (Fin m) (Fin m) (ZMod 2)) : Prop :=
  (∀ i : Fin m, U i i = 1) ∧ (∀ (i c : Fin m), c.val < i.val → U i c = 0)

instance instDecidableIsUnitUpperTri {m : ℕ} (U : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Decidable (IsUnitUpperTri U) := by
  unfold IsUnitUpperTri
  infer_instance

/-- Unit upper-triangular `m × m` matrices over `𝔽₂`. -/
abbrev UnitUpper (m : ℕ) := { U : Matrix (Fin m) (Fin m) (ZMod 2) // IsUnitUpperTri U }

/-- Conjugation by `J_m` identifies unit lower-triangular matrices with unit upper-triangular ones. -/
def unitLowerEquivUpper (m : ℕ) : Scrambler m m ≃ UnitUpper m where
  toFun L :=
    ⟨antiDiag m * L.1 * antiDiag m,
     ⟨fun i => by
        rw [mul_antiDiag_apply, antiDiag_mul_apply]
        exact L.2.1 i.rev i.rev rfl,
      fun i c hlt => by
        rw [mul_antiDiag_apply, antiDiag_mul_apply]
        apply L.2.2 i.rev c.rev
        rw [Fin.val_rev, Fin.val_rev]
        omega⟩⟩
  invFun U :=
    ⟨antiDiag m * U.1 * antiDiag m,
     ⟨fun i c heq => by
        have hic : i = c := Fin.ext heq
        subst hic
        rw [mul_antiDiag_apply, antiDiag_mul_apply]
        exact U.2.1 i.rev,
      fun i c hlt => by
        rw [mul_antiDiag_apply, antiDiag_mul_apply]
        apply U.2.2 i.rev c.rev
        rw [Fin.val_rev, Fin.val_rev]
        omega⟩⟩
  left_inv L := by
    apply Subtype.ext
    calc antiDiag m * (antiDiag m * L.1 * antiDiag m) * antiDiag m
        = (antiDiag m * antiDiag m) * L.1 * (antiDiag m * antiDiag m) := by
            simp only [Matrix.mul_assoc]
      _ = L.1 := by rw [antiDiag_mul_self, Matrix.one_mul, Matrix.mul_one]
  right_inv U := by
    apply Subtype.ext
    calc antiDiag m * (antiDiag m * U.1 * antiDiag m) * antiDiag m
        = (antiDiag m * antiDiag m) * U.1 * (antiDiag m * antiDiag m) := by
            simp only [Matrix.mul_assoc]
      _ = U.1 := by rw [antiDiag_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Block peeling of a `(m + 1) × (m + 1)` unit lower-triangular matrix into its top-left
`m × m` block and its bottom row `ℓ ∈ 𝔽₂^m`. -/
def unitLowerSnoc (m : ℕ) : Scrambler (m + 1) (m + 1) ≃ Scrambler m m × (Fin m → ZMod 2) where
  toFun L :=
    (⟨Matrix.of fun i j => L.1 i.castSucc j.castSucc,
      ⟨fun i j heq => L.2.1 i.castSucc j.castSucc (by simpa using heq),
       fun i j hlt => L.2.2 i.castSucc j.castSucc (by simpa using hlt)⟩⟩,
     fun j => L.1 (Fin.last m) j.castSucc)
  invFun p :=
    ⟨Matrix.of fun i j =>
      if hi : i.val < m then
        if hj : j.val < m then p.1.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < m then p.2 ⟨j.val, hj⟩ else 1,
     ⟨fun i j heq => by
        simp only [Matrix.of_apply]
        by_cases hi : i.val < m
        · have hj : j.val < m := by omega
          simp only [dif_pos hi, dif_pos hj]
          exact p.1.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ heq
        · have hj : ¬ j.val < m := by omega
          simp [dif_neg hi, dif_neg hj],
      fun i j hlt => by
        have hi : i.val < m := by omega
        simp only [Matrix.of_apply, dif_pos hi]
        split_ifs with hj
        · exact p.1.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hlt
        · rfl⟩⟩
  left_inv L := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with hi hj hj'
    · rfl
    · exact (L.2.2 i j (by omega)).symm
    · have hlast : i = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hlast]
      rfl
    · have heq : i.val = j.val := by omega
      exact (L.2.1 i j heq).symm
  right_inv p := by
    rcases p with ⟨L', ℓ⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      simp [Matrix.of_apply]
    · funext j
      simp [Matrix.of_apply]

/-- Block peeling of a `(m + 1) × (m + 1)` unit upper-triangular matrix into its top-left
`m × m` block and its last column `u ∈ 𝔽₂^m`. -/
def unitUpperSnoc (m : ℕ) : UnitUpper (m + 1) ≃ UnitUpper m × (Fin m → ZMod 2) where
  toFun U :=
    (⟨Matrix.of fun i j => U.1 i.castSucc j.castSucc,
      ⟨fun i => U.2.1 i.castSucc,
       fun i j hlt => U.2.2 i.castSucc j.castSucc (by simpa using hlt)⟩⟩,
     fun i => U.1 i.castSucc (Fin.last m))
  invFun p :=
    ⟨Matrix.of fun i j =>
      if hi : i.val < m then
        if hj : j.val < m then p.1.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else p.2 ⟨i.val, hi⟩
      else
        if hj : j.val < m then 0 else 1,
     ⟨fun i => by
        simp only [Matrix.of_apply]
        by_cases hi : i.val < m
        · simp only [dif_pos hi]
          exact p.1.2.1 ⟨i.val, hi⟩
        · simp [dif_neg hi],
      fun i j hlt => by
        have hj : j.val < m := by omega
        simp only [Matrix.of_apply]
        split_ifs with hi
        · exact p.1.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hlt
        · simp⟩⟩
  left_inv U := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with hi hj hj'
    · rfl
    · have hlast : j = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hlast]
      rfl
    · exact (U.2.2 i j (by omega)).symm
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      exact (U.2.1 i).symm
  right_inv p := by
    rcases p with ⟨U', u⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      simp [Matrix.of_apply]
    · funext i
      simp [Matrix.of_apply]

lemma card_scrambler_sq_mul_self (m : ℕ) :
    Fintype.card (Scrambler m m) * Fintype.card (Scrambler m m) = 2 ^ (m * (m - 1)) := by
  induction m with
  | zero =>
    have h1 : Fintype.card (Scrambler 0 0) = 1 := by
      rw [card_scrambler]
      have hemp : Fintype.card (FreePos 0 0) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun p => Fin.elim0 p.1.1⟩
      rw [hemp, pow_zero]
    simp [h1]
  | succ k ih =>
    have hsnoc : Fintype.card (Scrambler (k + 1) (k + 1)) = Fintype.card (Scrambler k k) * 2 ^ k := by
      rw [Fintype.card_congr (unitLowerSnoc k), Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
    rw [hsnoc]
    calc (Fintype.card (Scrambler k k) * 2 ^ k) * (Fintype.card (Scrambler k k) * 2 ^ k)
        = (Fintype.card (Scrambler k k) * Fintype.card (Scrambler k k)) * (2 ^ k * 2 ^ k) := by ring
      _ = 2 ^ (k * (k - 1)) * 2 ^ (k + k) := by rw [ih, pow_add]
      _ = 2 ^ (k * (k - 1) + (k + k)) := by rw [← pow_add]
      _ = 2 ^ ((k + 1) * k) := by
          congr 1
          cases k with
          | zero => simp
          | succ n =>
            simp only [Nat.add_sub_cancel]
            ring

lemma dotProduct_vecMul_eq {r m : ℕ}
    (z : Fin r → ZMod 2) (W : Matrix (Fin r) (Fin m) (ZMod 2)) (u : Fin m → ZMod 2) :
    dotProduct (z ᵥ* W) u = dotProduct z (W *ᵥ u) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Row-injectivity of a matrix `W ∈ 𝔽₂^{r × m}` (`rank W = r`). -/
def RowInj {r m : ℕ} (W : Matrix (Fin r) (Fin m) (ZMod 2)) : Prop :=
  Function.Injective (fun z : Fin r → ZMod 2 => z ᵥ* W)

lemma rowInj_le {r m : ℕ} {W : Matrix (Fin r) (Fin m) (ZMod 2)} (hW : RowInj W) : r ≤ m := by
  have hcard := Fintype.card_le_of_injective _ hW
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard

lemma mulVec_surjective_of_rowInj {r m : ℕ} {W : Matrix (Fin r) (Fin m) (ZMod 2)}
    (hW : RowInj W) : Function.Surjective (Matrix.mulVecLin W) := by
  set f := Matrix.mulVecLin W
  set R := LinearMap.range f
  have hfin_eq : Module.finrank (ZMod 2) R = Module.finrank (ZMod 2) (Fin r → ZMod 2) := by
    have hle : Module.finrank (ZMod 2) R ≤ r := by
      have := Submodule.finrank_le R
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    by_contra hne
    have hlt : Module.finrank (ZMod 2) R < r := lt_of_le_of_ne hle hne
    let d := Module.finrank (ZMod 2) R
    let b := Module.finBasis (ZMod 2) R
    let evalR : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun z i => dotProduct z (b i).1
        map_add' := fun z₁ z₂ => by ext i; simp [add_dotProduct]
        map_smul' := fun a z => by ext i; simp [smul_dotProduct] }
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker evalR) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker evalR
      have hdom : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hrg : Module.finrank (ZMod 2) (LinearMap.range evalR) ≤ d := by
        have := Submodule.finrank_le (LinearMap.range evalR)
        rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      omega
    let bk := Module.finBasis (ZMod 2) (LinearMap.ker evalR)
    let z : Fin r → ZMod 2 := (bk ⟨0, hker_pos⟩).1
    have hz_ne : z ≠ 0 := by
      intro h0
      have hsub : bk ⟨0, hker_pos⟩ = 0 := Subtype.ext h0
      exact bk.ne_zero ⟨0, hker_pos⟩ hsub
    have hz_ker : ∀ i : Fin d, dotProduct z (b i).1 = 0 := by
      intro i
      have := (bk ⟨0, hker_pos⟩).2
      rw [LinearMap.mem_ker] at this
      exact congrFun this i
    have hz_R : ∀ v : R, dotProduct z v.1 = 0 := by
      intro v
      have hrepr : v = ∑ i : Fin d, b.repr v i • b i := (b.sum_repr v).symm
      have hval : v.1 = ∑ i : Fin d, b.repr v i • (b i).1 := by
        simpa using congrArg Subtype.val hrepr
      rw [hval, dotProduct_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [dotProduct_smul, hz_ker i, smul_zero]
    have hzw : z ᵥ* W = 0 := by
      ext c
      have h1 : dotProduct (z ᵥ* W) (Pi.single c 1) = 0 := by
        rw [dotProduct_vecMul_eq]
        exact hz_R ⟨f (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩
      simpa [dotProduct_single] using h1
    have hz0 : z = 0 := hW (by dsimp only; rw [hzw, Matrix.zero_vecMul])
    exact hz_ne hz0
  have htop : R = ⊤ := Submodule.eq_top_of_finrank_eq hfin_eq
  intro y
  have hy : y ∈ R := htop ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hy

/-- Affine fiber cardinality: for row-injective `W ∈ 𝔽₂^{r × m}`, every fiber `{u | W *ᵥ u = y}`
has exact cardinality `2 ^ (m - r)`. -/
lemma card_mulVec_eq_of_rowInj {r m : ℕ} {W : Matrix (Fin r) (Fin m) (ZMod 2)}
    (hW : RowInj W) (y : Fin r → ZMod 2) :
    Fintype.card { u : Fin m → ZMod 2 // W *ᵥ u = y } = 2 ^ (m - r) := by
  have hsurj := mulVec_surjective_of_rowInj hW
  obtain ⟨u₀, hu₀⟩ := hsurj y
  change W *ᵥ u₀ = y at hu₀
  let f := Matrix.mulVecLin W
  letI : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  have hequiv : { u : Fin m → ZMod 2 // W *ᵥ u = y } ≃ LinearMap.ker f :=
    { toFun := fun ⟨u, hu⟩ =>
        ⟨u + u₀, by
          rw [LinearMap.mem_ker, map_add]
          change W *ᵥ u + W *ᵥ u₀ = 0
          rw [hu, hu₀]
          ext i; exact zmod2_add_self _⟩
      invFun := fun ⟨v, hv⟩ =>
        ⟨v + u₀, by
          have hv' : W *ᵥ v = 0 := LinearMap.mem_ker.mp hv
          change f (v + u₀) = y
          rw [map_add]
          change W *ᵥ v + W *ᵥ u₀ = y
          rw [hv', hu₀, zero_add]⟩
      left_inv := fun ⟨u, _⟩ => by
        apply Subtype.ext
        ext c
        simp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero]
      right_inv := fun ⟨v, _⟩ => by
        apply Subtype.ext
        ext c
        simp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero] }
  rw [Fintype.card_congr hequiv, card_eq_two_pow_finrank]
  congr 1
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrg : Module.finrank (ZMod 2) (LinearMap.range f) = r := by
    have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

private lemma mul_unitLowerSnoc_last {r m : ℕ} (K : Matrix (Fin r) (Fin (m + 1)) (ZMod 2))
    (L' : Scrambler m m) (ℓ : Fin m → ZMod 2) (i : Fin r) :
    (K * ((unitLowerSnoc m).symm (L', ℓ)).1) i (Fin.last m) = K i (Fin.last m) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, unitLowerSnoc, Equiv.coe_fn_symm_mk,
    Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  rw [Finset.sum_eq_zero (fun x _ => by simp [x.isLt]), zero_add, mul_one]

private lemma mul_unitLowerSnoc_castSucc {r m : ℕ} (K : Matrix (Fin r) (Fin (m + 1)) (ZMod 2))
    (L' : Scrambler m m) (ℓ : Fin m → ZMod 2) (i : Fin r) (j : Fin m) :
    (K * ((unitLowerSnoc m).symm (L', ℓ)).1) i j.castSucc =
      ((Matrix.of fun (a : Fin r) (b : Fin m) => K a b.castSucc) * L'.1) i j + K i (Fin.last m) * ℓ j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, unitLowerSnoc, Equiv.coe_fn_symm_mk,
    Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, j.isLt]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.isLt]

private lemma mul_unitUpperSnoc_last {r m : ℕ} (W : Matrix (Fin r) (Fin (m + 1)) (ZMod 2))
    (U' : UnitUpper m) (u : Fin m → ZMod 2) (i : Fin r) :
    (W * ((unitUpperSnoc m).symm (U', u)).1) i (Fin.last m) =
      ((Matrix.of fun (a : Fin r) (b : Fin m) => W a b.castSucc) *ᵥ u) i + W i (Fin.last m) := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, unitUpperSnoc,
    Equiv.coe_fn_symm_mk, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_self_iff_false,
    ↓reduceDIte, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.isLt]

private lemma mul_unitUpperSnoc_castSucc {r m : ℕ} (W : Matrix (Fin r) (Fin (m + 1)) (ZMod 2))
    (U' : UnitUpper m) (u : Fin m → ZMod 2) (i : Fin r) (j : Fin m) :
    (W * ((unitUpperSnoc m).symm (U', u)).1) i j.castSucc =
      ((Matrix.of fun (a : Fin r) (b : Fin m) => W a b.castSucc) * U'.1) i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, unitUpperSnoc, Equiv.coe_fn_symm_mk,
    Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, j.isLt,
    mul_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.isLt]

/-- Core `s = 2` block-peeling induction (Route B): for every `m ≥ 1`, every `r`, and every
`K₁, W ∈ 𝔽₂^{r × m}` with `W` row-injective,
  `#{(L, U) ∈ L_m × U_m : K₁ * L = W * U} ≤ 2 ^ ((m - r) * (m - 1))`. -/
theorem card_lu_solutions_le : ∀ m : ℕ, 1 ≤ m →
    ∀ (r : ℕ) (K₁ W : Matrix (Fin r) (Fin m) (ZMod 2)), RowInj W →
      Fintype.card { p : Scrambler m m × UnitUpper m // K₁ * p.1.1 = W * p.2.1 } ≤
        2 ^ ((m - r) * (m - 1)) := by
  intro m hm
  refine Nat.le_induction ?base ?step m hm
  case base =>
    intro r K₁ W _
    have hcard_tot : Fintype.card (Scrambler 1 1 × UnitUpper 1) = 1 := by
      rw [Fintype.card_prod, ← Fintype.card_congr (unitLowerEquivUpper 1)]
      simpa using card_scrambler_sq_mul_self 1
    calc Fintype.card { p : Scrambler 1 1 × UnitUpper 1 // K₁ * p.1.1 = W * p.2.1 }
        ≤ Fintype.card (Scrambler 1 1 × UnitUpper 1) := Fintype.card_subtype_le _
      _ = 1 := hcard_tot
      _ = 2 ^ ((1 - r) * (1 - 1)) := by simp
  case step =>
    intro m hm ih r K₁ W hW
    by_cases hne : Nonempty { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) //
        K₁ * p.1.1 = W * p.2.1 }
    swap
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
      exact Nat.zero_le _
    rcases hne with ⟨⟨⟨L₀, U₀⟩, hLU₀⟩⟩
    let K₁' : Matrix (Fin r) (Fin m) (ZMod 2) := Matrix.of fun i j => K₁ i j.castSucc
    let c₁ : Fin r → ZMod 2 := fun i => K₁ i (Fin.last m)
    let W' : Matrix (Fin r) (Fin m) (ZMod 2) := Matrix.of fun i j => W i j.castSucc
    let c₂ : Fin r → ZMod 2 := fun i => W i (Fin.last m)
    -- Split into Case 1 (`c₁ = 0`) and Case 2 (`c₁ ≠ 0`)
    by_cases hc₁ : c₁ = 0
    · -- Case 1: `c₁ = 0`
      -- Prove `RowInj W'` from existence of `(L₀, U₀)`
      let u₀ : Fin m → ZMod 2 := (unitUpperSnoc m U₀).2
      have hu₀ : W' *ᵥ u₀ = c₂ := by
        ext i
        have hcol := congrFun (congrFun hLU₀ i) (Fin.last m)
        have hL0 : (K₁ * L₀.1) i (Fin.last m) = 0 := by
          have := mul_unitLowerSnoc_last K₁ (unitLowerSnoc m L₀).1 (unitLowerSnoc m L₀).2 i
          rw [(unitLowerSnoc m).symm_apply_apply L₀] at this
          rw [this]
          exact congrFun hc₁ i
        have hU0 : (W * U₀.1) i (Fin.last m) = (W' *ᵥ u₀) i + c₂ i := by
          have := mul_unitUpperSnoc_last W (unitUpperSnoc m U₀).1 (unitUpperSnoc m U₀).2 i
          rwa [(unitUpperSnoc m).symm_apply_apply U₀] at this
        rw [hL0, hU0] at hcol
        exact (zmod2_add_eq_zero_iff _ _).mp hcol.symm
      have hW' : RowInj W' := by
        intro z₁ z₂ hz
        have hdiff : (z₁ + z₂) ᵥ* W' = 0 := by
          ext j
          have h1 : (z₁ ᵥ* W') j = (z₂ ᵥ* W') j := congrFun hz j
          simp only [Matrix.add_vecMul, Pi.add_apply, Pi.zero_apply]
          exact (zmod2_add_eq_zero_iff _ _).mpr h1
        have hlast : dotProduct (z₁ + z₂) c₂ = 0 := by
          rw [← hu₀, ← dotProduct_vecMul_eq, hdiff, zero_dotProduct]
        have hfull : (z₁ + z₂) ᵥ* W = 0 := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · exact hlast
          · intro k
            exact congrFun hdiff k
        have hz0 : z₁ + z₂ = 0 := hW (by dsimp only; rw [hfull, Matrix.zero_vecMul])
        ext i
        exact (zmod2_add_eq_zero_iff _ _).mp (congrFun hz0 i)
      have hr_le : r ≤ m := rowInj_le hW'
      -- Inject solutions into `{(L', U') // K₁' * L' = W' * U'} × {u // W' *ᵥ u = c₂} × (Fin m → ZMod 2)`
      let φ : { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) // K₁ * p.1.1 = W * p.2.1 } →
          { q : Scrambler m m × UnitUpper m // K₁' * q.1.1 = W' * q.2.1 } ×
          { u : Fin m → ZMod 2 // W' *ᵥ u = c₂ } ×
          (Fin m → ZMod 2) :=
        fun ⟨⟨L, U⟩, hLU⟩ =>
          let L' := (unitLowerSnoc m L).1
          let ℓ := (unitLowerSnoc m L).2
          let U' := (unitUpperSnoc m U).1
          let u := (unitUpperSnoc m U).2
          (⟨(L', U'), by
              ext i j
              have hij := congrFun (congrFun hLU i) j.castSucc
              have hL' : (K₁ * L.1) i j.castSucc = (K₁' * L'.1) i j := by
                have := mul_unitLowerSnoc_castSucc K₁ L' ℓ i j
                rw [(unitLowerSnoc m).symm_apply_apply L] at this
                have hc0 : K₁ i (Fin.last m) = 0 := congrFun hc₁ i
                simpa [K₁', hc0] using this
              have hU' : (W * U.1) i j.castSucc = (W' * U'.1) i j := by
                have := mul_unitUpperSnoc_castSucc W U' u i j
                rwa [(unitUpperSnoc m).symm_apply_apply U] at this
              rw [← hL', ← hU']
              exact hij⟩,
           ⟨u, by
              ext i
              have hcol := congrFun (congrFun hLU i) (Fin.last m)
              have hL0 : (K₁ * L.1) i (Fin.last m) = 0 := by
                have := mul_unitLowerSnoc_last K₁ L' ℓ i
                rw [(unitLowerSnoc m).symm_apply_apply L] at this
                rw [this]; exact congrFun hc₁ i
              have hU0 : (W * U.1) i (Fin.last m) = (W' *ᵥ u) i + c₂ i := by
                have := mul_unitUpperSnoc_last W U' u i
                rwa [(unitUpperSnoc m).symm_apply_apply U] at this
              rw [hL0, hU0] at hcol
              exact (zmod2_add_eq_zero_iff _ _).mp hcol.symm⟩,
           ℓ)
      have hφ_inj : Function.Injective φ := by
        rintro ⟨⟨L₁, U₁⟩, h₁⟩ ⟨⟨L₂, U₂⟩, h₂⟩ heq
        have hLU' : ((unitLowerSnoc m L₁).1, (unitUpperSnoc m U₁).1) =
            ((unitLowerSnoc m L₂).1, (unitUpperSnoc m U₂).1) :=
          congrArg (fun x => x.1.1) heq
        have hu' : (unitUpperSnoc m U₁).2 = (unitUpperSnoc m U₂).2 :=
          congrArg (fun x => x.2.1.1) heq
        have hℓ' : (unitLowerSnoc m L₁).2 = (unitLowerSnoc m L₂).2 :=
          congrArg (fun x => x.2.2) heq
        have hL'_eq : (unitLowerSnoc m L₁).1 = (unitLowerSnoc m L₂).1 := congrArg (fun x => x.1) hLU'
        have hU'_eq : (unitUpperSnoc m U₁).1 = (unitUpperSnoc m U₂).1 := congrArg (fun x => x.2) hLU'
        have hL : L₁ = L₂ := (unitLowerSnoc m).injective (Prod.ext hL'_eq hℓ')
        have hU : U₁ = U₂ := (unitUpperSnoc m).injective (Prod.ext hU'_eq hu')
        exact Subtype.ext (Prod.ext hL hU)
      calc Fintype.card { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) // K₁ * p.1.1 = W * p.2.1 }
          ≤ Fintype.card ({ q : Scrambler m m × UnitUpper m // K₁' * q.1.1 = W' * q.2.1 } ×
              { u : Fin m → ZMod 2 // W' *ᵥ u = c₂ } × (Fin m → ZMod 2)) :=
            Fintype.card_le_of_injective φ hφ_inj
        _ = Fintype.card { q : Scrambler m m × UnitUpper m // K₁' * q.1.1 = W' * q.2.1 } *
              (Fintype.card { u : Fin m → ZMod 2 // W' *ᵥ u = c₂ } *
               Fintype.card (Fin m → ZMod 2)) := by
            rw [Fintype.card_prod, Fintype.card_prod]
        _ ≤ 2 ^ ((m - r) * (m - 1)) * (2 ^ (m - r) * 2 ^ m) := by
            have h1 := ih r K₁' W' hW'
            have h2 := card_mulVec_eq_of_rowInj hW' c₂
            have h3 : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
              rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
            rw [h2, h3]
            exact Nat.mul_le_mul_right _ h1
        _ = 2 ^ ((m + 1 - r) * (m + 1 - 1)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            have hsub : m + 1 - r = (m - r) + 1 := by omega
            have hsub1 : m + 1 - 1 = m := by omega
            rw [hsub, hsub1]
            cases m with
            | zero => omega
            | succ k =>
              simp only [Nat.add_sub_cancel]
              ring
    · -- Case 2: `c₁ ≠ 0`
      have hex : ∃ i₀ : Fin r, c₁ i₀ ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hc₁ (funext hall)
      obtain ⟨i₀, hi₀_ne⟩ := hex
      have hi₀ : c₁ i₀ = 1 := (zmod2_ne_zero_iff _).mp hi₀_ne
      have hr_pos : 0 < r := Fin.pos i₀
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
      -- Row-eliminate `c₁` using row `i₀`
      let K₁_new : Matrix (Fin (r' + 1)) (Fin (m + 1)) (ZMod 2) :=
        Matrix.of fun i j => if i = i₀ then K₁ i₀ j else K₁ i j + c₁ i * K₁ i₀ j
      let W_new : Matrix (Fin (r' + 1)) (Fin (m + 1)) (ZMod 2) :=
        Matrix.of fun i j => if i = i₀ then W i₀ j else W i j + c₁ i * W i₀ j
      have hsol_iff : ∀ (L : Scrambler (m + 1) (m + 1)) (U : UnitUpper (m + 1)),
          K₁ * L.1 = W * U.1 → K₁_new * L.1 = W_new * U.1 := by
        intro L U hLU
        ext i j
        simp only [Matrix.mul_apply, K₁_new, W_new, Matrix.of_apply]
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte]
          exact congrFun (congrFun hLU i) j
        · simp only [if_neg hi, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          have h1 : ∑ x : Fin (m + 1), K₁ i x * L.1 x j = ∑ x : Fin (m + 1), W i x * U.1 x j :=
            congrFun (congrFun hLU i) j
          have h2 : ∑ x : Fin (m + 1), K₁ i₀ x * L.1 x j = ∑ x : Fin (m + 1), W i₀ x * U.1 x j :=
            congrFun (congrFun hLU i₀) j
          rw [h1, h2]
      have hW_new : RowInj W_new := by
        intro z₁ z₂ hz
        let z : Fin (r' + 1) → ZMod 2 := z₁ + z₂
        have hz_eq : z ᵥ* W_new = 0 := by
          ext j
          have h1 : (z₁ ᵥ* W_new) j = (z₂ ᵥ* W_new) j := congrFun hz j
          simp only [z, Matrix.add_vecMul, Pi.add_apply, Pi.zero_apply]
          exact (zmod2_add_eq_zero_iff _ _).mpr h1
        let z' : Fin (r' + 1) → ZMod 2 := fun i =>
          if i = i₀ then z i₀ + ∑ k ∈ Finset.univ.erase i₀, z k * c₁ k else z i
        have hz'W : z' ᵥ* W = 0 := by
          ext j
          have h0 := congrFun hz_eq j
          simp only [Matrix.vecMul, dotProduct, W_new, Matrix.of_apply, Pi.zero_apply] at h0 ⊢
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0 ⊢
          have hrest_z' : ∑ k ∈ Finset.univ.erase i₀, z' k * W k j =
              ∑ k ∈ Finset.univ.erase i₀, z k * W k j := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [z', (Finset.mem_erase.mp hk).1]
          have hrest_0 : ∑ k ∈ Finset.univ.erase i₀, z k * (if k = i₀ then W i₀ j else W k j + c₁ k * W i₀ j) =
              (∑ k ∈ Finset.univ.erase i₀, z k * W k j) +
              (∑ k ∈ Finset.univ.erase i₀, z k * c₁ k) * W i₀ j := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [if_neg (Finset.mem_erase.mp hk).1]
            ring
          simp only [↓reduceIte] at h0
          rw [hrest_0] at h0
          rw [hrest_z']
          simp only [z', ↓reduceIte]
          calc (z i₀ + ∑ k ∈ Finset.univ.erase i₀, z k * c₁ k) * W i₀ j +
                ∑ k ∈ Finset.univ.erase i₀, z k * W k j
              = z i₀ * W i₀ j + (∑ k ∈ Finset.univ.erase i₀, z k * W k j +
                (∑ k ∈ Finset.univ.erase i₀, z k * c₁ k) * W i₀ j) := by ring
            _ = 0 := h0
        have hz'0 : z' = 0 := hW (by dsimp only; rw [hz'W, Matrix.zero_vecMul])
        have hz_ne0 : ∀ k, k ≠ i₀ → z k = 0 := by
          intro k hk
          have := congrFun hz'0 k
          simpa [z', hk] using this
        have hz_i0 : z i₀ = 0 := by
          have h1 := congrFun hz'0 i₀
          simp only [z', ↓reduceIte, Pi.zero_apply] at h1
          have hsum0 : ∑ k ∈ Finset.univ.erase i₀, z k * c₁ k = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            rw [hz_ne0 k (Finset.mem_erase.mp hk).1, zero_mul]
          rwa [hsum0, add_zero] at h1
        ext i
        by_cases hi : i = i₀
        · subst hi; exact (zmod2_add_eq_zero_iff _ _).mp hz_i0
        · exact (zmod2_add_eq_zero_iff _ _).mp (hz_ne0 i hi)
      -- Drop row `i₀` via `i₀.succAbove : Fin r' → Fin (r' + 1)`
      let Ktilde : Matrix (Fin r') (Fin m) (ZMod 2) :=
        Matrix.of fun k j => K₁_new (i₀.succAbove k) j.castSucc
      let Wtilde : Matrix (Fin r') (Fin m) (ZMod 2) :=
        Matrix.of fun k j => W_new (i₀.succAbove k) j.castSucc
      let c2tilde : Fin r' → ZMod 2 := fun k => W_new (i₀.succAbove k) (Fin.last m)
      have hc1_new_zero : ∀ k : Fin r', K₁_new (i₀.succAbove k) (Fin.last m) = 0 := by
        intro k
        have hne : i₀.succAbove k ≠ i₀ := Fin.succAbove_ne i₀ k
        simp only [K₁_new, Matrix.of_apply, if_neg hne]
        change c₁ (i₀.succAbove k) + c₁ (i₀.succAbove k) * c₁ i₀ = 0
        rw [hi₀, mul_one, zmod2_add_self]
      have hc1_new_one : K₁_new i₀ (Fin.last m) = 1 := by
        simp only [K₁_new, Matrix.of_apply, ↓reduceIte]
        exact hi₀
      -- Prove `RowInj Wtilde` using `(L₀, U₀)`
      have hLU₀_new : K₁_new * L₀.1 = W_new * U₀.1 := hsol_iff L₀ U₀ hLU₀
      let u₀ : Fin m → ZMod 2 := (unitUpperSnoc m U₀).2
      have hu₀_tilde : Wtilde *ᵥ u₀ = c2tilde := by
        ext k
        have hcol := congrFun (congrFun hLU₀_new (i₀.succAbove k)) (Fin.last m)
        have hL0 : (K₁_new * L₀.1) (i₀.succAbove k) (Fin.last m) = 0 := by
          have := mul_unitLowerSnoc_last K₁_new (unitLowerSnoc m L₀).1 (unitLowerSnoc m L₀).2 (i₀.succAbove k)
          rw [(unitLowerSnoc m).symm_apply_apply L₀] at this
          rw [this, hc1_new_zero k]
        have hU0 : (W_new * U₀.1) (i₀.succAbove k) (Fin.last m) = (Wtilde *ᵥ u₀) k + c2tilde k := by
          have := mul_unitUpperSnoc_last W_new (unitUpperSnoc m U₀).1 (unitUpperSnoc m U₀).2 (i₀.succAbove k)
          rw [(unitUpperSnoc m).symm_apply_apply U₀] at this
          simpa [Wtilde, c2tilde, Matrix.mulVec, dotProduct] using this
        rw [hL0, hU0] at hcol
        exact (zmod2_add_eq_zero_iff _ _).mp hcol.symm
      have hWtilde : RowInj Wtilde := by
        intro z₁ z₂ hz
        let z : Fin r' → ZMod 2 := z₁ + z₂
        have hzW : z ᵥ* Wtilde = 0 := by
          ext j
          have h1 : (z₁ ᵥ* Wtilde) j = (z₂ ᵥ* Wtilde) j := congrFun hz j
          simp only [z, Matrix.add_vecMul, Pi.add_apply, Pi.zero_apply]
          exact (zmod2_add_eq_zero_iff _ _).mpr h1
        have hzc2 : dotProduct z c2tilde = 0 := by
          rw [← hu₀_tilde, ← dotProduct_vecMul_eq, hzW, zero_dotProduct]
        let z_ext' : Fin (r' + 1) → ZMod 2 := fun i =>
          ∑ k : Fin r', if i = i₀.succAbove k then z k else 0
        have hz_ext'_at : ∀ k : Fin r', z_ext' (i₀.succAbove k) = z k := by
          intro k
          dsimp only [z_ext']
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'
            have hne : i₀.succAbove k ≠ i₀.succAbove k' := fun h =>
              hk' (Fin.succAbove_right_injective h).symm
            rw [if_neg hne]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hz_ext'_i0 : z_ext' i₀ = 0 := by
          dsimp only [z_ext']
          apply Finset.sum_eq_zero
          intro k _
          rw [if_neg (Fin.succAbove_ne i₀ k).symm]
        have hz_ext'_W : z_ext' ᵥ* W_new = 0 := by
          ext j
          have hsum_eq : (z_ext' ᵥ* W_new) j = ∑ k : Fin r', z k * W_new (i₀.succAbove k) j := by
            simp only [Matrix.vecMul, dotProduct]
            rw [Fin.sum_univ_succAbove _ i₀, hz_ext'_i0, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hz_ext'_at k]
          rw [hsum_eq]
          refine Fin.lastCases ?_ ?_ j
          · exact hzc2
          · intro c
            exact congrFun hzW c
        have hz_ext'_0 : z_ext' = 0 := hW_new (by dsimp only; rw [hz_ext'_W, Matrix.zero_vecMul])
        ext k
        have hk0 : z k = 0 := by
          rw [← hz_ext'_at k, hz_ext'_0]; rfl
        exact (zmod2_add_eq_zero_iff _ _).mp hk0
      -- Inject solutions into `{(L', U') // Ktilde * L' = Wtilde * U'} × {u // Wtilde *ᵥ u = c2tilde}`
      let ψ : { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) // K₁ * p.1.1 = W * p.2.1 } →
          { q : Scrambler m m × UnitUpper m // Ktilde * q.1.1 = Wtilde * q.2.1 } ×
          { u : Fin m → ZMod 2 // Wtilde *ᵥ u = c2tilde } :=
        fun ⟨⟨L, U⟩, hLU⟩ =>
          have hLU_new : K₁_new * L.1 = W_new * U.1 := hsol_iff L U hLU
          let L' := (unitLowerSnoc m L).1
          let ℓ := (unitLowerSnoc m L).2
          let U' := (unitUpperSnoc m U).1
          let u := (unitUpperSnoc m U).2
          (⟨(L', U'), by
              ext k j
              have hkj := congrFun (congrFun hLU_new (i₀.succAbove k)) j.castSucc
              have hL' : (K₁_new * L.1) (i₀.succAbove k) j.castSucc = (Ktilde * L'.1) k j := by
                have := mul_unitLowerSnoc_castSucc K₁_new L' ℓ (i₀.succAbove k) j
                rw [(unitLowerSnoc m).symm_apply_apply L, hc1_new_zero k, zero_mul, add_zero] at this
                simpa [Ktilde, Matrix.mul_apply] using this
              have hU' : (W_new * U.1) (i₀.succAbove k) j.castSucc = (Wtilde * U'.1) k j := by
                have := mul_unitUpperSnoc_castSucc W_new U' u (i₀.succAbove k) j
                rw [(unitUpperSnoc m).symm_apply_apply U] at this
                simpa [Wtilde, Matrix.mul_apply] using this
              rw [← hL', ← hU']
              exact hkj⟩,
           ⟨u, by
              ext k
              have hcol := congrFun (congrFun hLU_new (i₀.succAbove k)) (Fin.last m)
              have hL0 : (K₁_new * L.1) (i₀.succAbove k) (Fin.last m) = 0 := by
                have := mul_unitLowerSnoc_last K₁_new L' ℓ (i₀.succAbove k)
                rw [(unitLowerSnoc m).symm_apply_apply L] at this
                rw [this, hc1_new_zero k]
              have hU0 : (W_new * U.1) (i₀.succAbove k) (Fin.last m) = (Wtilde *ᵥ u) k + c2tilde k := by
                have := mul_unitUpperSnoc_last W_new U' u (i₀.succAbove k)
                rw [(unitUpperSnoc m).symm_apply_apply U] at this
                simpa [Wtilde, c2tilde, Matrix.mulVec, dotProduct] using this
              rw [hL0, hU0] at hcol
              exact (zmod2_add_eq_zero_iff _ _).mp hcol.symm⟩)
      have hψ_inj : Function.Injective ψ := by
        rintro ⟨⟨L₁, U₁⟩, h₁⟩ ⟨⟨L₂, U₂⟩, h₂⟩ heq
        have hLU' : ((unitLowerSnoc m L₁).1, (unitUpperSnoc m U₁).1) =
            ((unitLowerSnoc m L₂).1, (unitUpperSnoc m U₂).1) :=
          congrArg (fun x => x.1.1) heq
        have hu' : (unitUpperSnoc m U₁).2 = (unitUpperSnoc m U₂).2 :=
          congrArg (fun x => x.2.1) heq
        have hL'_eq : (unitLowerSnoc m L₁).1 = (unitLowerSnoc m L₂).1 := congrArg (fun x => x.1) hLU'
        have hU'_eq : (unitUpperSnoc m U₁).1 = (unitUpperSnoc m U₂).1 := congrArg (fun x => x.2) hLU'
        -- Row `i₀` uniquely determines `ℓ` from `(L', U')`!
        have hℓ_eq : (unitLowerSnoc m L₁).2 = (unitLowerSnoc m L₂).2 := by
          have h1' := hsol_iff L₁ U₁ h₁
          have h2' := hsol_iff L₂ U₂ h₂
          funext j
          have e1 := congrFun (congrFun h1' i₀) j.castSucc
          have e2 := congrFun (congrFun h2' i₀) j.castSucc
          have hl1 := mul_unitLowerSnoc_castSucc K₁_new (unitLowerSnoc m L₁).1 (unitLowerSnoc m L₁).2 i₀ j
          have hl2 := mul_unitLowerSnoc_castSucc K₁_new (unitLowerSnoc m L₂).1 (unitLowerSnoc m L₂).2 i₀ j
          have hu1 := mul_unitUpperSnoc_castSucc W_new (unitUpperSnoc m U₁).1 (unitUpperSnoc m U₁).2 i₀ j
          have hu2 := mul_unitUpperSnoc_castSucc W_new (unitUpperSnoc m U₂).1 (unitUpperSnoc m U₂).2 i₀ j
          rw [(unitLowerSnoc m).symm_apply_apply L₁, hc1_new_one, one_mul] at hl1
          rw [(unitLowerSnoc m).symm_apply_apply L₂, hc1_new_one, one_mul] at hl2
          rw [(unitUpperSnoc m).symm_apply_apply U₁] at hu1
          rw [(unitUpperSnoc m).symm_apply_apply U₂] at hu2
          rw [hl1, hu1] at e1
          rw [hl2, hu2, ← hL'_eq, ← hU'_eq] at e2
          have hsum := e1.trans e2.symm
          exact add_left_cancel hsum
        have hL : L₁ = L₂ := (unitLowerSnoc m).injective (Prod.ext hL'_eq hℓ_eq)
        have hU : U₁ = U₂ := (unitUpperSnoc m).injective (Prod.ext hU'_eq hu')
        exact Subtype.ext (Prod.ext hL hU)
      have hr'_le : r' ≤ m := rowInj_le hWtilde
      calc Fintype.card { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) // K₁ * p.1.1 = W * p.2.1 }
          ≤ Fintype.card ({ q : Scrambler m m × UnitUpper m // Ktilde * q.1.1 = Wtilde * q.2.1 } ×
              { u : Fin m → ZMod 2 // Wtilde *ᵥ u = c2tilde }) :=
            Fintype.card_le_of_injective ψ hψ_inj
        _ = Fintype.card { q : Scrambler m m × UnitUpper m // Ktilde * q.1.1 = Wtilde * q.2.1 } *
              Fintype.card { u : Fin m → ZMod 2 // Wtilde *ᵥ u = c2tilde } := Fintype.card_prod _ _
        _ ≤ 2 ^ ((m - r') * (m - 1)) * 2 ^ (m - r') := by
            rw [card_mulVec_eq_of_rowInj hWtilde c2tilde]
            exact Nat.mul_le_mul_right _ (ih r' Ktilde Wtilde hWtilde)
        _ = 2 ^ ((m + 1 - (r' + 1)) * (m + 1 - 1)) := by
            rw [← pow_add]
            congr 1
            have hsub1 : m + 1 - (r' + 1) = m - r' := by omega
            have hsub2 : m + 1 - 1 = m := by omega
            rw [hsub1, hsub2]
            cases m with
            | zero => omega
            | succ k =>
              simp only [Nat.add_sub_cancel]
              ring

/-- Exact `s = 2` upper bound for the anti-diagonal pair `(I_m, J_m)` under full `E = ∞`
semantics: `R_{m,r}(I_m, J_m) ≤ min(r, m)` for all `m ≥ 1, r ≥ 1`. -/
theorem rankDeficiency_dim_two_antidiag_le {m r : ℕ} (hm : 1 ≤ m) :
    rankDeficiency (![1, antiDiag m] : Fin 2 → Matrix (Fin m) (Fin m) (ZMod 2)) r ≤
      ((min r m : ℕ) : ℝ) := by
  let G : Fin 2 → Matrix (Fin m) (Fin m) (ZMod 2) := ![1, antiDiag m]
  have hG : ∀ j : Fin 2, IsUnit (G j).det := by
    intro j
    fin_cases j
    · simp [G]
    · exact isUnit_det_antiDiag m
  rw [show ((min r m : ℕ) : ℝ) = (((min r m : ℕ) : ℤ) : ℝ) by norm_num,
      rankDeficiency_le_int_iff (by omega) G ((min r m : ℕ) : ℤ)]
  intro V hV
  refine survivalProb_le_of_truncated_bound G hG (fun k => ((min k m : ℕ) : ℤ))
    (by dsimp; omega) (fun k => by dsimp; omega) ?_ r V hV
  intro r' hr' W hW hWh
  rw [← survivalProbAt_eq_survivalProb G W le_rfl hWh]
  unfold survivalProbAt
  -- Identify `Fin 2 → Scrambler m m` with `Scrambler m m × UnitUpper m`
  let eW : Fin r' ≃ W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW.2.1])).symm
  let K₁ : Matrix (Fin r') (Fin m) (ZMod 2) := Matrix.of fun i l => (eW i).1 0 l.val
  let K₂ : Matrix (Fin r') (Fin m) (ZMod 2) := Matrix.of fun i l => (eW i).1 1 l.val
  let Wmat : Matrix (Fin r') (Fin m) (ZMod 2) := K₂ * antiDiag m
  let eLU : (Fin 2 → Scrambler m m) ≃ Scrambler m m × UnitUpper m :=
    { toFun := fun M => (M 0, unitLowerEquivUpper m (M 1))
      invFun := fun p => ![p.1, (unitLowerEquivUpper m).symm p.2]
      left_inv := fun M => by
        funext j
        fin_cases j <;> simp
      right_inv := fun ⟨L, U⟩ => by simp }
  have hsurv_iff : ∀ M : Fin 2 → Scrambler m m,
      AllSurviveAt G M W ↔ K₁ * (eLU M).1.1 = Wmat * (eLU M).2.1 := by
    intro M
    constructor
    · intro hS
      ext i c
      have h0 := congrFun (hS (eW i).1 (eW i).2) c
      simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
        Pi.add_apply, Matrix.vecMul, dotProduct, G, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mul_one, Pi.zero_apply] at h0
      have heq := (zmod2_add_eq_zero_iff _ _).mp h0
      have hL : (K₁ * (eLU M).1.1) i c = ∑ l : Fin m, (eW i).1 0 l.val * (M 0).1 l c := by
        simp [K₁, eLU, Matrix.mul_apply]
      have hR : (Wmat * (eLU M).2.1) i c =
          ∑ l : Fin m, (eW i).1 1 l.val * ((M 1).1 * antiDiag m) l c := by
        have hmat : Wmat * (eLU M).2.1 = K₂ * ((M 1).1 * antiDiag m) := by
          simp only [Wmat, eLU, unitLowerEquivUpper, Equiv.coe_fn_mk]
          calc K₂ * antiDiag m * (antiDiag m * (M 1).1 * antiDiag m)
              = K₂ * (antiDiag m * antiDiag m) * ((M 1).1 * antiDiag m) := by
                  simp only [Matrix.mul_assoc]
            _ = K₂ * ((M 1).1 * antiDiag m) := by rw [antiDiag_mul_self, Matrix.mul_one]
        rw [hmat]
        simp [K₂, Matrix.mul_apply]
      rw [hL, hR]
      exact heq
    · intro hmat k hk
      let i : Fin r' := eW.symm ⟨k, hk⟩
      have hik : (eW i).1 = k := by simp [i]
      ext c
      have h1 := congrFun (congrFun hmat i) c
      have hL : (K₁ * (eLU M).1.1) i c = ∑ l : Fin m, k 0 l.val * (M 0).1 l c := by
        simp [K₁, eLU, Matrix.mul_apply, hik]
      have hR : (Wmat * (eLU M).2.1) i c =
          ∑ l : Fin m, k 1 l.val * ((M 1).1 * antiDiag m) l c := by
        have hm2 : Wmat * (eLU M).2.1 = K₂ * ((M 1).1 * antiDiag m) := by
          simp only [Wmat, eLU, unitLowerEquivUpper, Equiv.coe_fn_mk]
          calc K₂ * antiDiag m * (antiDiag m * (M 1).1 * antiDiag m)
              = K₂ * (antiDiag m * antiDiag m) * ((M 1).1 * antiDiag m) := by
                  simp only [Matrix.mul_assoc]
            _ = K₂ * ((M 1).1 * antiDiag m) := by rw [antiDiag_mul_self, Matrix.mul_one]
        rw [hm2]
        simp [K₂, Matrix.mul_apply, hik]
      rw [hL, hR] at h1
      simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
        Pi.add_apply, Matrix.vecMul, dotProduct, G, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mul_one, Pi.zero_apply]
      exact (zmod2_add_eq_zero_iff _ _).mpr h1
  have hcard_filt :
      (Finset.univ.filter (fun M : Fin 2 → Scrambler m m => AllSurviveAt G M W)).card =
        Fintype.card { p : Scrambler m m × UnitUpper m // K₁ * p.1.1 = Wmat * p.2.1 } := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨M, hM⟩ => ⟨eLU M, (hsurv_iff M).mp hM⟩
        invFun := fun ⟨p, hp⟩ => ⟨eLU.symm p, (hsurv_iff (eLU.symm p)).mpr (by simpa using hp)⟩
        left_inv := fun ⟨M, _⟩ => Subtype.ext (eLU.symm_apply_apply M)
        right_inv := fun ⟨p, _⟩ => Subtype.ext (eLU.apply_symm_apply p) }
  have hcard_tot : Fintype.card (Fin 2 → Scrambler m m) = 2 ^ (m * (m - 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, sq]
    exact card_scrambler_sq_mul_self m
  rw [hcard_filt, hcard_tot]
  by_cases hne : Nonempty { p : Scrambler m m × UnitUpper m // K₁ * p.1.1 = Wmat * p.2.1 }
  swap
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne), Nat.cast_zero, zero_div]
    exact two_zpow_nonneg _
  rcases hne with ⟨⟨⟨L₀, U₀⟩, hLU₀⟩⟩
  -- Existence of `(L₀, U₀)` + linear independence of `W` implies `RowInj Wmat`!
  have hWmat : RowInj Wmat := by
    intro z₁ z₂ hz
    let z : Fin r' → ZMod 2 := z₁ + z₂
    have hzW : z ᵥ* Wmat = 0 := by
      ext c
      have h1 : (z₁ ᵥ* Wmat) c = (z₂ ᵥ* Wmat) c := congrFun hz c
      simp only [z, Matrix.add_vecMul, Pi.add_apply, Pi.zero_apply]
      exact (zmod2_add_eq_zero_iff _ _).mpr h1
    have hzK₂ : z ᵥ* K₂ = 0 := by
      calc z ᵥ* K₂ = z ᵥ* (Wmat * antiDiag m) := by
              simp [Wmat, Matrix.mul_assoc, antiDiag_mul_self]
        _ = (z ᵥ* Wmat) ᵥ* antiDiag m := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hzW, Matrix.zero_vecMul]
    have hzK₁L : (z ᵥ* K₁) ᵥ* L₀.1 = 0 := by
      rw [Matrix.vecMul_vecMul, hLU₀, ← Matrix.vecMul_vecMul, hzW, Matrix.zero_vecMul]
    have hzK₁ : z ᵥ* K₁ = 0 := vecMul_eq_zero_of_unitLowerTri L₀ hzK₁L
    have hlin : ∑ i : Fin r', z i • (eW i : Freq 2) = 0 := by
      ext j l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_finset_sum,
        Finsupp.coe_smul, Pi.zero_apply, Finsupp.zero_apply]
      by_cases hl : l < m
      · fin_cases j
        · simpa [K₁, Matrix.vecMul, dotProduct] using congrFun hzK₁ ⟨l, hl⟩
        · simpa [K₂, Matrix.vecMul, dotProduct] using congrFun hzK₂ ⟨l, hl⟩
      · apply Finset.sum_eq_zero
        intro i _
        rw [apply_eq_zero_of_finsetHeight_le hWh (eW i).2 j (by omega), mul_zero]
    have hli_eW : LinearIndependent (ZMod 2) (fun i : Fin r' => (eW i : Freq 2)) :=
      hW.2.2.comp eW eW.injective
    have hz0 := Fintype.linearIndependent_iff.mp hli_eW z hlin
    ext i
    exact (zmod2_add_eq_zero_iff _ _).mp (hz0 i)
  have hr'_le : r' ≤ m := rowInj_le hWmat
  have hbound := card_lu_solutions_le m hm r' K₁ Wmat hWmat
  have hcast : (Fintype.card { p : Scrambler m m × UnitUpper m // K₁ * p.1.1 = Wmat * p.2.1 } : ℝ) ≤
      (2 : ℝ) ^ ((m - r') * (m - 1)) := by exact_mod_cast hbound
  have hden : (0 : ℝ) < ((2 ^ (m * (m - 1)) : ℕ) : ℝ) := by positivity
  calc (Fintype.card { p : Scrambler m m × UnitUpper m // K₁ * p.1.1 = Wmat * p.2.1 } : ℝ) /
        ((2 ^ (m * (m - 1)) : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((m - r') * (m - 1)) / (2 : ℝ) ^ (m * (m - 1)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_right hcast (by positivity)
    _ = (2 : ℝ) ^ (((((m - r') * (m - 1) : ℕ) : ℤ)) - ((m * (m - 1) : ℕ) : ℤ)) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    _ = (2 : ℝ) ^ ((((min r' m : ℕ) : ℤ)) - ((m * r' : ℕ) : ℤ)) := by
        congr 1
        have hmin : min r' m = r' := min_eq_left hr'_le
        rw [hmin]
        have h1 : ((m - r' : ℕ) : ℤ) = (m : ℤ) - (r' : ℤ) := Int.ofNat_sub hr'_le
        have h2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
        push_cast [h1, h2]
        ring

/-! ### Section 4: Unified Refined Universal Lower Bound `L_new(s, m, r)` & `s = 2` Optimality -/

/-- The column-rank capacity `f_r(t) = ∑_{u=0}^{t-1} min(r, u)` bounding the image dimension of
the strictly lower-triangular scrambling map `N ↦ W * N` for `W ∈ 𝔽₂^{r × t}`. -/
def fCap (r t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, min r u

lemma two_mul_fCap_of_le {r t : ℕ} (h : t ≤ r) : 2 * fCap r t = t * (t - 1) := by
  induction t with
  | zero => simp [fCap]
  | succ k ih =>
    have hk : k ≤ r := by omega
    rw [fCap, Finset.sum_range_succ, mul_add]
    have hmin : min r k = k := min_eq_right hk
    rw [hmin, ← fCap, ih hk]
    cases k with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring

lemma two_mul_fCap_of_ge {r t : ℕ} (h : r ≤ t) : 2 * fCap r t + r * (r + 1) = 2 * r * t := by
  refine Nat.le_induction ?base ?step t h
  case base =>
    rw [two_mul_fCap_of_le le_rfl]
    cases r with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring
  case step =>
    intro k hk ih
    rw [fCap, Finset.sum_range_succ, mul_add, min_eq_left hk, ← fCap]
    linarith

/-- Strictly lower-triangular `t × t` binary matrices parameterized column-by-column. -/
abbrev SLTBlock (t : ℕ) := (c : Fin t) → { a : Fin t // c.val < a.val } → ZMod 2

lemma card_gt_fin (t : ℕ) (c : Fin t) :
    Fintype.card { a : Fin t // c.val < a.val } = t - 1 - c.val := by
  rw [← Fintype.card_fin (t - 1 - c.val)]
  apply Fintype.card_congr
  refine
    { toFun := fun a => ⟨a.1.val - c.val - 1, by omega⟩
      invFun := fun u => ⟨⟨c.val + 1 + u.val, by omega⟩, by dsimp; omega⟩
      left_inv := fun ⟨a, ha⟩ => Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun u => Fin.ext (by dsimp; omega) }

/-- Splitting a square `m × m` unit lower-triangular scrambler into its top-left `t × t`
strictly lower-triangular block `SLTBlock t` and the remaining free entries in rows `≥ t`. -/
def scramblerEquivSLTBlock {m t : ℕ} (ht : t ≤ m) :
    Scrambler m m ≃ SLTBlock t × ({ p : FreePos m m // t ≤ p.1.1.val } → ZMod 2) where
  toFun M :=
    (fun c a => M.1 ⟨a.1.val, lt_of_lt_of_le a.1.isLt ht⟩ ⟨c.val, lt_of_lt_of_le c.isLt ht⟩,
     fun q => M.1 q.1.1.1 q.1.1.2)
  invFun p :=
    (scramblerEquivFree m m).symm fun pos =>
      if h : pos.1.1.val < t then
        p.1 ⟨pos.1.2.val, by omega⟩ ⟨⟨pos.1.1.val, h⟩, pos.2⟩
      else
        p.2 ⟨pos, by omega⟩
  left_inv M := by
    apply (scramblerEquivFree m m).injective
    rw [Equiv.apply_symm_apply]
    funext ⟨⟨i, c⟩, hic⟩
    simp only [scramblerEquivFree, Equiv.coe_fn_mk]
    split_ifs with hi <;> rfl
  right_inv p := by
    rcases p with ⟨N, R⟩
    apply Prod.ext
    · funext c ⟨a, hca⟩
      simp only [scramblerEquivFree, Equiv.coe_fn_symm_mk, Matrix.of_apply, dif_pos hca,
        dif_pos a.isLt]
    · funext ⟨⟨⟨i, c⟩, hic⟩, hi⟩
      have hnot : ¬ i.val < t := by dsimp at hi; omega
      simp only [scramblerEquivFree, Equiv.coe_fn_symm_mk, Matrix.of_apply, dif_pos hic,
        dif_neg hnot]

/-- Unified refined universal lower bound (`L_new(s, m, r)`):
For EVERY `s, m, r : ℕ`, EVERY truncation vector `t : Fin s → ℕ` with `t j ≤ m` and
`∑ j, t j = m + r`, and EVERY tuple of generating matrices `G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)`
(singular or nonsingular):
  `R_{m,r}(G) ≥ m * r - ∑ j, fCap r (t j)`. -/
theorem rankDeficiency_ge_refined {s m r : ℕ}
    (t : Fin s → ℕ) (ht : ∀ j, t j ≤ m) (hsum : ∑ j : Fin s, t j = m + r)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (m * r : ℝ) - ∑ j : Fin s, (fCap r (t j) : ℝ) ≤ rankDeficiency G r := by
  -- Step 1: Extract `r` linearly independent vectors in the left kernel of the stacked top-`t j` rows
  let DomW := ∀ j : Fin s, Fin (t j) → ZMod 2
  let Φ : DomW →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun x col =>
        ∑ j : Fin s, ∑ a : Fin (t j), x j a * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col
      map_add' := fun x y => by
        ext col
        change (∑ j : Fin s, ∑ a : Fin (t j), (x j a + y j a) * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col) =
          (∑ j : Fin s, ∑ a : Fin (t j), x j a * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col) +
          (∑ j : Fin s, ∑ a : Fin (t j), y j a * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col)
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext col
        change (∑ j : Fin s, ∑ a : Fin (t j), (c * x j a) * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col) =
          c * ∑ j : Fin s, ∑ a : Fin (t j), x j a * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col
        simp only [mul_assoc, Finset.mul_sum] }
  have hfin_dom : Module.finrank (ZMod 2) DomW = m + r := by
    dsimp only [DomW]
    rw [Module.finrank_pi_fintype]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hker_ge : r ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hrg : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ m := by
      have := Submodule.finrank_le (LinearMap.range Φ)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  let bker := Module.finBasis (ZMod 2) (LinearMap.ker Φ)
  let w : Fin r → DomW := fun i => (bker ⟨i.val, lt_of_lt_of_le i.isLt hker_ge⟩).1
  have hw_ker : ∀ i : Fin r, Φ (w i) = 0 := fun i =>
    LinearMap.mem_ker.mp (bker ⟨i.val, lt_of_lt_of_le i.isLt hker_ge⟩).2
  have hw_li : LinearIndependent (ZMod 2) w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let c' : Fin (Module.finrank (ZMod 2) (LinearMap.ker Φ)) → ZMod 2 := fun idx =>
      if h : idx.val < r then c ⟨idx.val, h⟩ else 0
    have hsum' : ∑ idx, c' idx • bker idx = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
      rw [← Finset.sum_subset
            (s₁ := Finset.univ.image (fun a : Fin r =>
              (⟨a.val, lt_of_lt_of_le a.isLt hker_ge⟩ : Fin (Module.finrank (ZMod 2) (LinearMap.ker Φ)))))
            (Finset.subset_univ _)]
      · rw [Finset.sum_image (by
            intro a _ b _ hab
            dsimp only at hab
            exact Fin.ext (congrArg (Fin.val : Fin (Module.finrank (ZMod 2) (LinearMap.ker Φ)) → ℕ) hab))]
        have heq :
            ∑ a : Fin r, c' ⟨a.val, lt_of_lt_of_le a.isLt hker_ge⟩ •
              (bker ⟨a.val, lt_of_lt_of_le a.isLt hker_ge⟩).1 =
            ∑ a : Fin r, c a • w a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [c', w, a.isLt, ↓reduceDIte]
        rw [heq, hc]
      · intro idx _ hnot
        have hge : ¬ idx.val < r := by
          intro hlt
          apply hnot
          exact Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [c', hge]
    have h0 := Fintype.linearIndependent_iff.mp bker.linearIndependent c' hsum'
      ⟨i.val, lt_of_lt_of_le i.isLt hker_ge⟩
    simpa [c', i.isLt] using h0
  -- Embed `DomW` injectively into `Freq s`
  let embedDom : DomW →ₗ[ZMod 2] Freq s :=
    { toFun := fun x j => ∑ a : Fin (t j), Finsupp.single a.val (x j a)
      map_add' := fun x y => by
        ext j l
        change (∑ a : Fin (t j), Finsupp.single a.val (x j a + y j a)) l =
          (∑ a : Fin (t j), Finsupp.single a.val (x j a)) l +
          (∑ a : Fin (t j), Finsupp.single a.val (y j a)) l
        simp only [Finsupp.single_add, Finset.sum_add_distrib, Finsupp.add_apply]
      map_smul' := fun c x => by
        ext j l
        change (∑ a : Fin (t j), Finsupp.single a.val (c * x j a)) l =
          c * (∑ a : Fin (t j), Finsupp.single a.val (x j a)) l
        simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp }
  have hembed_apply : ∀ (x : DomW) (j : Fin s) (l : ℕ),
      embedDom x j l = if hl : l < t j then x j ⟨l, hl⟩ else 0 := by
    intro x j l
    simp only [embedDom, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.single_apply]
    split_ifs with hl
    · rw [Finset.sum_eq_single ⟨l, hl⟩]
      · simp
      · intro a _ ha
        have hne : a.val ≠ l := fun h => ha (Fin.ext h)
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro a _
      have hne : a.val ≠ l := by omega
      rw [if_neg hne]
  have hembed_inj : Function.Injective embedDom := by
    intro x y hxy
    funext j a
    have h1 : embedDom x j a.val = embedDom y j a.val := by rw [hxy]
    simpa [hembed_apply, a.isLt] using h1
  let k : Fin r → Freq s := fun i => embedDom (w i)
  have hk_li : LinearIndependent (ZMod 2) k := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : embedDom (∑ i : Fin r, c i • w i) = embedDom 0 := by
      rw [map_sum, map_zero]
      simpa [k] using hc
    exact Fintype.linearIndependent_iff.mp hw_li c (hembed_inj h1)
  have hk_inj : Function.Injective k := hk_li.injective
  let V : Finset (Freq s) := Finset.univ.image k
  have hV_valid : IsValidFreqSet r V := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hk_li.ne_zero i
    · rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]
    · let eV : Fin r ≃ V :=
        Equiv.ofBijective
          (fun i : Fin r => (⟨k i, Finset.mem_image_of_mem k (Finset.mem_univ i)⟩ : V))
          ⟨fun a b h => hk_inj (congrArg (Subtype.val : V → Freq s) h),
           fun ⟨u, hu⟩ => by
             rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
             exact ⟨i, rfl⟩⟩
      have heq : (fun u : V => (u : Freq s)) = k ∘ eV.symm := by
        funext ⟨u, hu⟩
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        change k i = k (eV.symm (eV i))
        rw [eV.symm_apply_apply]
      rw [heq]
      exact hk_li.comp eV.symm eV.symm.injective
  have hV_height : finsetHeight V ≤ m := by
    apply Finset.sup_le
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    apply Finset.sup_le
    intro j _
    apply Finset.sup_le
    intro l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [hembed_apply] at hl
    split_ifs at hl with hlt
    · have := ht j; omega
    · exact absurd rfl hl
  -- Step 2: Factor the survival condition `AllSurviveAt G M V` through column-wise maps `colMap j c`
  let colMap : ∀ (j : Fin s) (c : Fin (t j)),
      ({ a : Fin (t j) // c.val < a.val } → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    fun j c =>
      { toFun := fun v i => ∑ a : { a : Fin (t j) // c.val < a.val }, w i j a.1 * v a
        map_add' := fun v₁ v₂ => by
          ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun d v => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring }
  let DomN := ∀ j : Fin s, SLTBlock (t j)
  let Mid := ∀ j : Fin s, ∀ c : Fin (t j), LinearMap.range (colMap j c)
  let A' : DomN →ₗ[ZMod 2] Mid :=
    { toFun := fun N j c => ⟨colMap j c (N j c), ⟨N j c, rfl⟩⟩
      map_add' := fun N₁ N₂ => by
        funext j c
        apply Subtype.ext
        exact map_add (colMap j c) (N₁ j c) (N₂ j c)
      map_smul' := fun d N => by
        funext j c
        apply Subtype.ext
        exact map_smul (colMap j c) d (N j c) }
  let B_inc : Mid →ₗ[ZMod 2] (Fin r → Fin m → ZMod 2) :=
    { toFun := fun Y i col =>
        ∑ j : Fin s, ∑ c : Fin (t j), (Y j c).1 i * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col
      map_add' := fun Y₁ Y₂ => by
        ext i col
        change (∑ j : Fin s, ∑ c : Fin (t j),
          ((Y₁ j c).1 i + (Y₂ j c).1 i) * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col) =
          (∑ j : Fin s, ∑ c : Fin (t j), (Y₁ j c).1 i * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col) +
          (∑ j : Fin s, ∑ c : Fin (t j), (Y₂ j c).1 i * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col)
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun d Y => by
        ext i col
        change (∑ j : Fin s, ∑ c : Fin (t j),
          (d * (Y j c).1 i) * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col) =
          d * ∑ j : Fin s, ∑ c : Fin (t j), (Y j c).1 i * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col
        simp only [mul_assoc, Finset.mul_sum] }
  let Ψ : DomN →ₗ[ZMod 2] (Fin r → Fin m → ZMod 2) := B_inc.comp A'
  -- Step 3: Show `evalFreqAt G M (k i) col = Ψ (proj M) i col`
  let proj : (Fin s → Scrambler m m) → DomN :=
    fun M j => (scramblerEquivSLTBlock (ht j) (M j)).1
  have heval_eq : ∀ (M : Fin s → Scrambler m m) (i : Fin r) (col : Fin m),
      evalFreqAt G M (k i) col = Ψ (proj M) i col := by
    intro M i col
    have hphi0 : Φ (w i) col = 0 := congrFun (hw_ker i) col
    have hlhs :
        evalFreqAt G M (k i) col =
          Φ (w i) col +
            ∑ j : Fin s, ∑ a : Fin (t j), w i j a *
              ∑ c : Fin (t j),
                (if h : c.val < a.val then proj M j c ⟨a, h⟩ * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col
                 else 0) := by
      simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Matrix.vecMul, dotProduct, Φ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      -- Restrict the `Fin m` sum over `a` to `Fin (t j)`
      have ha_split :
          ∑ a : Fin m, k i j a.val * ((M j).1 * G j) a col =
            ∑ a : Fin (t j), w i j a * ((M j).1 * G j) ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE (ht j))) (Finset.subset_univ _)]
        · rw [Finset.sum_image (by intro x _ y _ hxy; exact Fin.castLE_injective (ht j) hxy)]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [k, hembed_apply, Fin.val_castLE, a.isLt, ↓reduceDIte]
          rfl
        · intro a _ ha
          have hge : ¬ a.val < t j := by
            intro hlt
            apply ha
            exact Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          simp [k, hembed_apply, hge]
      rw [ha_split, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add]
      congr 1
      -- Expand `((M j).1 * G j) ⟨a.val, _⟩ col` using unit lower-triangularity of `M j`
      simp only [Matrix.mul_apply]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE (ht j))) (Finset.subset_univ _)]
      · rw [Finset.sum_image (by intro x _ y _ hxy; exact Fin.castLE_injective (ht j) hxy)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag : (M j).1 ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ (Fin.castLE (ht j) a) = 1 :=
          (M j).2.1 _ _ rfl
        rw [hdiag, one_mul]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ (fun c : Fin (t j) =>
            if h : c.val < a.val then proj M j c ⟨a, h⟩ * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col
            else 0) (Finset.mem_univ a)]
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hne : c ≠ a := (Finset.mem_erase.mp hc).1
        by_cases hca : c.val < a.val
        · rw [dif_pos hca]
          rfl
        · rw [dif_neg hca]
          have hlt : a.val < c.val := by
            have hval_ne : c.val ≠ a.val := fun h => hne (Fin.ext h)
            omega
          rw [(M j).2.2 ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ (Fin.castLE (ht j) c) hlt, zero_mul]
      · intro b _ hb
        have hge : t j ≤ b.val := by
          by_contra hlt
          push_neg at hlt
          apply hb
          exact Finset.mem_image.mpr ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hab : a.val < b.val := lt_of_lt_of_le a.isLt hge
        rw [(M j).2.2 ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ b hab, zero_mul]
    rw [hlhs, hphi0, zero_add]
    -- Swap sums over `a` and `c` to match `Ψ (proj M) i col`
    simp only [Ψ, LinearMap.comp_apply, B_inc, A', colMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun a : Fin (t j) => c.val < a.val)
          (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun a ha => (⟨a, (Finset.mem_filter.mp ha).2⟩ : { a : Fin (t j) // c.val < a.val }))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun a _ => ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Subtype.ext rfl⟩)
        (fun a ha => by
          have hca : c.val < a.val := (Finset.mem_filter.mp ha).2
          rw [dif_pos hca, mul_assoc])
    · intro a _ ha
      have hnot : ¬ c.val < a.val := by
        intro hca
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩)
      rw [dif_neg hnot, mul_zero]
  have hsurv_iff : ∀ M : Fin s → Scrambler m m, AllSurviveAt G M V ↔ proj M ∈ LinearMap.ker Ψ := by
    intro M
    rw [LinearMap.mem_ker]
    constructor
    · intro hS
      ext i col
      rw [← heval_eq M i col]
      exact congrFun (hS (k i) (Finset.mem_image_of_mem k (Finset.mem_univ i))) col
    · intro hker u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      ext col
      rw [heval_eq M i col, hker]
      rfl
  -- Step 4: Exact survival probability `ℙ(V) = 2^{-finrank (range Ψ)}`
  letI : Fintype (LinearMap.ker Ψ) := Fintype.ofFinite _
  have hprob_eq :
      survivalProb G V = (2 : ℝ) ^ (-(Module.finrank (ZMod 2) (LinearMap.range Ψ) : ℤ)) := by
    rw [← survivalProbAt_eq_survivalProb G V le_rfl hV_height]
    unfold survivalProbAt
    let Rest := ∀ j : Fin s, { p : FreePos m m // t j ≤ p.1.1.val } → ZMod 2
    let e : (Fin s → Scrambler m m) ≃ DomN × Rest :=
      (Equiv.piCongrRight fun j => scramblerEquivSLTBlock (ht j)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
    have htot : Fintype.card (Fin s → Scrambler m m) = Fintype.card DomN * Fintype.card Rest := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    have hfilt :
        (Finset.univ.filter (fun M : Fin s → Scrambler m m => AllSurviveAt G M V)).card =
          Fintype.card (LinearMap.ker Ψ) * Fintype.card Rest := by
      rw [← Fintype.card_subtype, ← Fintype.card_prod]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨M, hM⟩ => (⟨(e M).1, (hsurv_iff M).mp hM⟩, (e M).2)
          invFun := fun ⟨⟨N, hN⟩, R⟩ =>
            ⟨e.symm (N, R), (hsurv_iff (e.symm (N, R))).mpr (by
              have hfst : proj (e.symm (N, R)) = N := congrArg Prod.fst (e.apply_symm_apply (N, R))
              rwa [hfst])⟩
          left_inv := fun ⟨M, _⟩ => Subtype.ext (e.symm_apply_apply M)
          right_inv := fun ⟨⟨N, _⟩, R⟩ => by
            dsimp only
            rw [Prod.mk.injEq]
            exact ⟨Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (N, R))),
                   congrArg Prod.snd (e.apply_symm_apply (N, R))⟩ }
    have hRpos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hfilt, htot, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (ne_of_gt hRpos)]
    rw [card_eq_two_pow_finrank (LinearMap.ker Ψ), card_eq_two_pow_finrank DomN,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
    have hdom_eq : Module.finrank (ZMod 2) DomN =
        Module.finrank (ZMod 2) (LinearMap.range Ψ) + Module.finrank (ZMod 2) (LinearMap.ker Ψ) :=
      hrk.symm
    rw [hdom_eq, pow_add, zpow_neg, zpow_natCast]
    have hker_pos : (2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker Ψ) ≠ 0 := by positivity
    rw [mul_comm ((2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.range Ψ)),
        div_mul_eq_div_div, div_self hker_pos, one_div]
  -- Step 5: Bound `finrank (range Ψ) ≤ ∑ j, fCap r (t j)`
  have hrank_le : Module.finrank (ZMod 2) (LinearMap.range Ψ) ≤ ∑ j : Fin s, fCap r (t j) := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.range Ψ) ≤
        Module.finrank (ZMod 2) (LinearMap.range B_inc) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range A' B_inc)
    have h2 : Module.finrank (ZMod 2) (LinearMap.range B_inc) ≤ Module.finrank (ZMod 2) Mid :=
      LinearMap.finrank_range_le B_inc
    have h3 : Module.finrank (ZMod 2) Mid =
        ∑ j : Fin s, ∑ c : Fin (t j), Module.finrank (ZMod 2) (LinearMap.range (colMap j c)) := by
      dsimp only [Mid]
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Module.finrank_pi_fintype]
    have h4 : ∀ (j : Fin s) (c : Fin (t j)),
        Module.finrank (ZMod 2) (LinearMap.range (colMap j c)) ≤ min r (t j - 1 - c.val) := by
      intro j c
      apply le_min
      · have := Submodule.finrank_le (LinearMap.range (colMap j c))
        rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      · have := LinearMap.finrank_range_le (colMap j c)
        rwa [Module.finrank_fintype_fun_eq_card, card_gt_fin] at this
    have h5 : ∀ j : Fin s, (∑ c : Fin (t j), min r (t j - 1 - c.val)) = fCap r (t j) := by
      intro j
      have hrev : (∑ c : Fin (t j), min r (t j - 1 - c.val)) = ∑ c : Fin (t j), min r c.val := by
        refine (Finset.sum_congr rfl fun c _ => ?_).trans
          (Equiv.sum_comp Fin.revPerm (fun c : Fin (t j) => min r c.val))
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 1
        omega
      rw [hrev, Fin.sum_univ_eq_sum_range (fun u => min r u) (t j)]
      rfl
    calc Module.finrank (ZMod 2) (LinearMap.range Ψ)
        ≤ Module.finrank (ZMod 2) Mid := le_trans h1 h2
      _ = ∑ j : Fin s, ∑ c : Fin (t j), Module.finrank (ZMod 2) (LinearMap.range (colMap j c)) := h3
      _ ≤ ∑ j : Fin s, ∑ c : Fin (t j), min r (t j - 1 - c.val) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun c _ => h4 j c
      _ = ∑ j : Fin s, fCap r (t j) := Finset.sum_congr rfl fun j _ => h5 j
  -- Step 6: Conclude `m * r - ∑ j, fCap r (t j) ≤ rankDeficiency G r`
  have hprob_ge : (2 : ℝ) ^ (-(∑ j : Fin s, fCap r (t j) : ℤ)) ≤ survivalProb G V := by
    rw [hprob_eq]
    apply zpow_le_zpow_right₀ (by norm_num)
    have : (Module.finrank (ZMod 2) (LinearMap.range Ψ) : ℤ) ≤ ((∑ j : Fin s, fCap r (t j) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hrank_le
    linarith
  have hmain := le_rankDeficiency_of_valid G hV_valid (two_zpow_pos _) hprob_ge
  rw [log2_two_zpow] at hmain
  push_cast at hmain
  linarith

/-- Quadratic universal lower bound in the small/linear-`r` regime (`(s - 1) * r ≤ m`):
For EVERY `s ≥ 2`, `m`, `r ≥ 1` with `(s - 1) * r ≤ m`, and EVERY tuple `G` (singular or not),
  `R_{m,r}(G) ≥ ((s - 2) * r² + s * r) / 2`. -/
theorem rankDeficiency_ge_quadratic {s m r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hmr : (s - 1) * r ≤ m) (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (((s - 2) * r ^ 2 + s * r : ℕ) : ℝ) / 2 ≤ rankDeficiency G r := by
  let j₀ : Fin s := ⟨0, by omega⟩
  let t : Fin s → ℕ := fun j => if j = j₀ then m - (s - 2) * r else r
  have ht : ∀ j : Fin s, t j ≤ m := by
    intro j
    dsimp only [t]
    split_ifs
    · omega
    · have : 1 * r ≤ (s - 1) * r := Nat.mul_le_mul_right r (by omega)
      omega
  have hsum : ∑ j : Fin s, t j = m + r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h0 : t j₀ = m - (s - 2) * r := by simp [t]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, t j = (s - 1) * r := by
      have hconst : ∑ j ∈ Finset.univ.erase j₀, t j = ∑ _j ∈ Finset.univ.erase j₀, r :=
        Finset.sum_congr rfl fun j hj => by simp [t, (Finset.mem_erase.mp hj).1]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin, smul_eq_mul]
    rw [h0, hrest]
    have hle : (s - 2) * r ≤ m := le_trans (Nat.mul_le_mul_right r (by omega)) hmr
    have hsplit : (s - 1) * r = (s - 2) * r + r := by
      have : s - 1 = (s - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    omega
  have href := rankDeficiency_ge_refined t ht hsum G
  -- Compute `2 * ∑ j, fCap r (t j)` in exact `ℕ` arithmetic
  have hfsum : 2 * ∑ j : Fin s, fCap r (t j) + ((s - 2) * r ^ 2 + s * r) = 2 * (m * r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), mul_add]
    have ht0_ge : r ≤ t j₀ := by
      simp only [t, ↓reduceIte]
      have hsplit : (s - 1) * r = (s - 2) * r + r := by
        have : s - 1 = (s - 2) + 1 := by omega
        rw [this, add_mul, one_mul]
      omega
    have hf0 := two_mul_fCap_of_ge ht0_ge
    have hrest : 2 * ∑ j ∈ Finset.univ.erase j₀, fCap r (t j) = (s - 1) * (r * (r - 1)) := by
      have hconst : ∑ j ∈ Finset.univ.erase j₀, fCap r (t j) =
          ∑ _j ∈ Finset.univ.erase j₀, fCap r r :=
        Finset.sum_congr rfl fun j hj => by simp [t, (Finset.mem_erase.mp hj).1]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin, smul_eq_mul, mul_left_comm, two_mul_fCap_of_le le_rfl]
    rw [hrest]
    have ht0_eq : t j₀ = m - (s - 2) * r := by simp [t]
    rw [ht0_eq] at hf0 ⊢
    zify [Nat.le_trans (Nat.mul_le_mul_right r (by omega : s - 2 ≤ s - 1)) hmr,
          (by omega : 2 ≤ s), (by omega : 1 ≤ s), hr] at hf0 ⊢
    have hf0' : (2 : ℤ) * (fCap r (m - (s - 2) * r) : ℤ) =
        2 * (r : ℤ) * ((m : ℤ) - ((s : ℤ) - 2) * (r : ℤ)) - (r : ℤ) * ((r : ℤ) + 1) := by
      linarith only [hf0]
    rw [hf0']
    ring
  have hfsum_real : 2 * (∑ j : Fin s, (fCap r (t j) : ℝ)) + (((s - 2) * r ^ 2 + s * r : ℕ) : ℝ) =
      2 * (m * r : ℝ) := by
    have hcast : ((2 * ∑ j : Fin s, fCap r (t j) + ((s - 2) * r ^ 2 + s * r) : ℕ) : ℝ) =
        ((2 * (m * r) : ℕ) : ℝ) := by exact_mod_cast hfsum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_mul] at hcast
    simpa using hcast
  linarith

/-- Full-`r` universal lower bound at `r = (s - 1) * m`:
For EVERY `s ≥ 2`, `m ≥ 1`, and EVERY tuple `G` (singular or not),
  `R_{m,(s-1)m}(G) ≥ ((s - 2) * m² + s * m) / 2`. -/
theorem rankDeficiency_ge_full_m {s m : ℕ} (hs : 2 ≤ s) (hm : 1 ≤ m)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (((s - 2) * m ^ 2 + s * m : ℕ) : ℝ) / 2 ≤ rankDeficiency G ((s - 1) * m) := by
  let t : Fin s → ℕ := fun _ => m
  have hsum : ∑ j : Fin s, t j = m + (s - 1) * m := by
    simp only [t, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have : s = 1 + (s - 1) := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  have href := rankDeficiency_ge_refined t (fun _ => le_rfl) hsum G
  have hmr : m ≤ (s - 1) * m := Nat.le_mul_of_pos_left m (by omega)
  have hfsum : 2 * ∑ j : Fin s, fCap ((s - 1) * m) (t j) + ((s - 2) * m ^ 2 + s * m) =
      2 * (m * ((s - 1) * m)) := by
    simp only [t, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_left_comm, two_mul_fCap_of_le hmr]
    zify [(by omega : 2 ≤ s), (by omega : 1 ≤ s), hm]
    ring
  have hfsum_real :
      2 * (∑ j : Fin s, (fCap ((s - 1) * m) (t j) : ℝ)) + (((s - 2) * m ^ 2 + s * m : ℕ) : ℝ) =
        2 * ((m : ℝ) * (((s - 1) * m : ℕ) : ℝ)) := by
    have hcast : ((2 * ∑ j : Fin s, fCap ((s - 1) * m) (t j) + ((s - 2) * m ^ 2 + s * m) : ℕ) : ℝ) =
        ((2 * (m * ((s - 1) * m)) : ℕ) : ℝ) := by exact_mod_cast hfsum
    push_cast at hcast ⊢
    exact hcast
  linarith

/-- Global optimality for `s = 2`: for EVERY pair `G` (singular or nonsingular) and EVERY
`m ≥ 1, r ≥ 1`, `R_{m,r}(G) ≥ min(r, m)`. -/
theorem rankDeficiency_ge_min_dim_two {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (G : Fin 2 → Matrix (Fin m) (Fin m) (ZMod 2)) :
    ((min r m : ℕ) : ℝ) ≤ rankDeficiency G r := by
  by_cases hrm : r ≤ m
  · rw [min_eq_left hrm]
    have hq := rankDeficiency_ge_quadratic (s := 2) le_rfl hr (by omega) G
    simpa using hq
  · push_neg at hrm
    rw [min_eq_right (le_of_lt hrm)]
    have hq := rankDeficiency_ge_quadratic (s := 2) le_rfl hm (by omega) G
    have hm_le : (m : ℝ) ≤ rankDeficiency G m := by simpa using hq
    exact le_trans hm_le (rankDeficiency_mono (by omega) G (le_of_lt hrm))

/-- Exact `s = 2` characterization for the anti-diagonal `(0, m, 2)`-net pair `(I_m, J_m)`
under exact `E = ∞` semantics: `R_{m,r}(I_m, J_m) = min(r, m)` for all `m ≥ 1, r ≥ 1`. -/
theorem exact_rankDeficiency_dim_two_antidiag {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    rankDeficiency (![1, antiDiag m] : Fin 2 → Matrix (Fin m) (Fin m) (ZMod 2)) r =
      ((min r m : ℕ) : ℝ) :=
  le_antisymm (rankDeficiency_dim_two_antidiag_le hm) (rankDeficiency_ge_min_dim_two hm hr _)

/-! ### Section 5: Universal Disproofs for `s ≥ 3` and Master Sharp Dichotomy -/

private lemma sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  refine Nat.le_induction ?base ?step k hk
  case base => decide
  case step =>
    intro n hn ih
    have h2n : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left h2n _
      _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih ih
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Universal disproof of Pan's Remark 8 / SolveAll uniform bound for ALL dimensions `s ≥ 3`:
for EVERY `s ≥ 3` and EVERY real constant `C`, there exist `m ≥ 1` and `r ≥ 1` such that
EVERY tuple of generating matrices `G` (singular or nonsingular) violates
`R_{m,r}(G) ≤ C * r * log₂(m + 1)`. -/
theorem disproof_for_dim_ge_three (s : ℕ) (hs : 3 ≤ s) (C : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ r : ℕ, 1 ≤ r ∧ ∀ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
      C * (r : ℝ) * log2 ((m : ℝ) + 1) < rankDeficiency G r := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * ((s - 1 : ℕ) : ℝ) * C / ((s - 2 : ℕ) : ℝ))
  let k := max 4 k₀
  have hk4 : 4 ≤ k := le_max_left 4 k₀
  have hs2_pos : (0 : ℝ) < ((s - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkC : 2 * ((s - 1 : ℕ) : ℝ) * C < ((s - 2 : ℕ) : ℝ) * (k : ℝ) := by
    have h1 : 2 * ((s - 1 : ℕ) : ℝ) * C / ((s - 2 : ℕ) : ℝ) < (k : ℝ) :=
      lt_of_lt_of_le hk₀ (Nat.cast_le.mpr (le_max_right 4 k₀))
    have h2 := (div_lt_iff₀ hs2_pos).mp h1
    linarith
  let m : ℕ := 2 ^ k - 1
  have h2k_ge : 16 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk4
    omega
  have hm1 : 1 ≤ m := by omega
  let r : ℕ := (s - 1) * m
  have hr1 : 1 ≤ r := Nat.mul_pos (by omega) hm1
  refine ⟨m, hm1, r, hr1, fun G => ?_⟩
  have hlog : log2 ((m : ℝ) + 1) = (k : ℝ) := by
    have hm_eq : (m : ℝ) + 1 = (2 : ℝ) ^ k := by
      have h1 : m + 1 = 2 ^ k := by omega
      exact_mod_cast h1
    rw [hm_eq, log2_two_pow]
  rw [hlog]
  have hlb := rankDeficiency_ge_full_m (by omega) hm1 G
  have hsq : ((k : ℝ) ^ 2) ≤ (2 : ℝ) ^ k := by exact_mod_cast sq_le_two_pow k hk4
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep1 : 2 * ((s - 1 : ℕ) : ℝ) * C * (k : ℝ) < ((s - 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right hkC hk_pos
    have hrhs : ((s - 2 : ℕ) : ℝ) * (k : ℝ) * (k : ℝ) = ((s - 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by ring
    linarith only [hmul, hrhs]
  have hstep2 : ((s - 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 < ((s - 2 : ℕ) : ℝ) * (m : ℝ) + (s : ℝ) := by
    have h2k_eq : (2 : ℝ) ^ k = (m : ℝ) + 1 := by
      have h1 : m + 1 = 2 ^ k := by omega
      exact_mod_cast h1.symm
    have hs_eq : (s : ℝ) = ((s - 2 : ℕ) : ℝ) + 2 := by
      have : s = (s - 2) + 2 := by omega
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt hs2_pos)
    rw [h2k_eq] at hmul
    linarith only [hmul, hs_eq]
  have hstep3 : C * (r : ℝ) * (k : ℝ) < (((s - 2) * m ^ 2 + s * m : ℕ) : ℝ) / 2 := by
    have hr_cast : (r : ℝ) = ((s - 1 : ℕ) : ℝ) * (m : ℝ) := by
      simp [r, Nat.cast_mul]
    rw [hr_cast]
    have hcomb : 2 * ((s - 1 : ℕ) : ℝ) * C * (k : ℝ) < ((s - 2 : ℕ) : ℝ) * (m : ℝ) + (s : ℝ) :=
      lt_trans hstep1 hstep2
    have hmul := mul_lt_mul_of_pos_right hcomb hm_pos
    push_cast
    linarith only [hmul]
  exact lt_of_lt_of_le hstep3 hlb

/-- Stronger universal disproof in the linear-`r` regime (`1 ≤ r ≤ α * m`):
For EVERY `s ≥ 3`, EVERY arbitrarily small positive slope `α > 0`, and EVERY real constant `C`,
there exist `m ≥ 1` and `r ≥ 1` with `r ≤ α * m` such that EVERY tuple of generating matrices `G`
violates `R_{m,r}(G) ≤ C * r * log₂(m + 1)`. -/
theorem disproof_linear_r_regime (s : ℕ) (hs : 3 ≤ s) (α : ℝ) (hα : 0 < α) (C : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ α * (m : ℝ) ∧
      ∀ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
        C * (r : ℝ) * log2 ((m : ℝ) + 1) < rankDeficiency G r := by
  have hs2_pos : (0 : ℝ) < ((s - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ((s - 2 : ℕ) : ℝ))
  let N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hNC : 2 * C < ((s - 2 : ℕ) : ℝ) * (N : ℝ) := by
    have h1 : 2 * C / ((s - 2 : ℕ) : ℝ) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_right 1 N₀))
    have h2 := (div_lt_iff₀ hs2_pos).mp h1
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (((N : ℝ) + α) / α)
  let k : ℕ := max 4 (max ((s - 1) * N + 1) k₁)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk_sr : (s - 1) * N + 1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_alpha : (N : ℝ) + α ≤ α * (k : ℝ) := by
    have h1 : ((N : ℝ) + α) / α < (k : ℝ) :=
      lt_of_lt_of_le hk₁ (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [mul_comm]
    exact le_of_lt ((div_lt_iff₀ hα).mp h1)
  let m : ℕ := 2 ^ k - 1
  have h2k_ge : 16 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk4
    omega
  have hm1 : 1 ≤ m := by omega
  let r : ℕ := N * k
  have hr1 : 1 ≤ r := Nat.mul_pos hN1 (by omega)
  have hsq : k ^ 2 ≤ 2 ^ k := sq_le_two_pow k hk4
  have hmr : (s - 1) * r ≤ m := by
    have h1 : (s - 1) * r + 1 ≤ k ^ 2 := by
      have hmul : ((s - 1) * N + 1) * k ≤ k * k := Nat.mul_le_mul_right k hk_sr
      have heq : (s - 1) * (N * k) + k = ((s - 1) * N + 1) * k := by ring
      have hksq : k * k = k ^ 2 := by ring
      dsimp only [r]
      omega
    omega
  have hslope : (r : ℝ) ≤ α * (m : ℝ) := by
    have h2k_eq : (2 : ℝ) ^ k = (m : ℝ) + 1 := by
      have h1 : m + 1 = 2 ^ k := by omega
      exact_mod_cast h1.symm
    have hsq_real : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast hsq
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (N : ℝ) * (k : ℝ) + α * (k : ℝ) ≤ α * (k : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hk_alpha (le_of_lt hk_pos)
      have hl : ((N : ℝ) + α) * (k : ℝ) = (N : ℝ) * (k : ℝ) + α * (k : ℝ) := by ring
      have hr' : α * (k : ℝ) * (k : ℝ) = α * (k : ℝ) ^ 2 := by ring
      linarith only [hmul, hl, hr']
    have h2 : α ≤ α * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hmul := mul_le_mul_of_nonneg_left hk1 (le_of_lt hα)
      linarith only [hmul]
    have h3 : α * (k : ℝ) ^ 2 ≤ α * ((m : ℝ) + 1) := by
      rw [← h2k_eq]
      exact mul_le_mul_of_nonneg_left hsq_real (le_of_lt hα)
    have hr_cast : (r : ℝ) = (N : ℝ) * (k : ℝ) := by simp [r, Nat.cast_mul]
    rw [hr_cast]
    linarith only [h1, h2, h3]
  refine ⟨m, hm1, r, hr1, hslope, fun G => ?_⟩
  have hlog : log2 ((m : ℝ) + 1) = (k : ℝ) := by
    have hm_eq : (m : ℝ) + 1 = (2 : ℝ) ^ k := by
      have h1 : m + 1 = 2 ^ k := by omega
      exact_mod_cast h1
    rw [hm_eq, log2_two_pow]
  rw [hlog]
  have hlb := rankDeficiency_ge_quadratic (by omega) hr1 hmr G
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : C * (r : ℝ) * (k : ℝ) < (((s - 2) * r ^ 2 + s * r : ℕ) : ℝ) / 2 := by
    have hr_cast : (r : ℝ) = (N : ℝ) * (k : ℝ) := by simp [r, Nat.cast_mul]
    have hsr_pos : (0 : ℝ) < (s : ℝ) * (r : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega)) hr_pos
    have h1 : 2 * C * ((r : ℝ) * (k : ℝ)) < ((s - 2 : ℕ) : ℝ) * (N : ℝ) * ((r : ℝ) * (k : ℝ)) :=
      mul_lt_mul_of_pos_right hNC (mul_pos hr_pos hk_pos)
    have h2 : ((s - 2 : ℕ) : ℝ) * (N : ℝ) * ((r : ℝ) * (k : ℝ)) = ((s - 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
      rw [hr_cast]; ring
    push_cast
    linarith
  exact lt_of_lt_of_le hlt hlb

/-- Master Sharp Dichotomy (Pan's nonsingular generating-matrix convention `G j ∈ GL_m(𝔽₂)`):
Under exact `E = ∞` random linear scrambling, there exist a constant `C > 0` (depending only on
dimension `s`) and nonsingular generating matrices `G_1, ..., G_s ∈ GL_m(𝔽₂)` satisfying the
uniform bound `R_{m,r}(G) ≤ C * r * log₂(m + 1)` for all `m, r ≥ 1` IF AND ONLY IF `s ≤ 2`. -/
theorem sharp_dichotomy (s : ℕ) (hs : 1 ≤ s) :
    (∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∃ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
      (∀ j, IsUnit (G j).det) ∧
      ∀ r : ℕ, 1 ≤ r → rankDeficiency G r ≤ C * (r : ℝ) * log2 ((m : ℝ) + 1)) ↔ s ≤ 2 := by
  constructor
  · rintro ⟨C, _, hbound⟩
    by_contra hgt
    push_neg at hgt
    obtain ⟨m, hm, r, hr, hviol⟩ := disproof_for_dim_ge_three s hgt C
    obtain ⟨G, _, hG⟩ := hbound m hm
    linarith [hG r hr, hviol G]
  · intro hs2
    interval_cases s
    · refine ⟨1, by norm_num, fun m hm => ⟨fun _ => 1, fun _ => by simp, fun r hr => ?_⟩⟩
      rw [exact_rankDeficiency_dim_one (fun _ => 1) (fun _ => by simp)]
      have hlog : 1 ≤ log2 ((m : ℝ) + 1) := by
        calc (1 : ℝ) = log2 2 := log2_two.symm
          _ ≤ log2 ((m : ℝ) + 1) := log2_mono (by norm_num) (by
              have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hprod : 0 ≤ (r : ℝ) * log2 ((m : ℝ) + 1) := mul_nonneg hr0 (by linarith only [hlog])
      linarith only [hprod]
    · refine ⟨1, by norm_num, fun m hm => ⟨![1, antiDiag m], ?_, fun r hr => ?_⟩⟩
      · intro j
        fin_cases j
        · simp
        · exact isUnit_det_antiDiag m
      · rw [exact_rankDeficiency_dim_two_antidiag hm hr]
        have hmin : ((min r m : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (min_le_left r m)
        have hlog : 1 ≤ log2 ((m : ℝ) + 1) := by
          calc (1 : ℝ) = log2 2 := log2_two.symm
            _ ≤ log2 ((m : ℝ) + 1) := log2_mono (by norm_num) (by
                have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                linarith)
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hmul : (r : ℝ) * 1 ≤ (r : ℝ) * log2 ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog hr0
        linarith only [hmin, hmul]

/-- Master Sharp Dichotomy without invertibility restriction (SolveAll arbitrary-matrix convention):
Existence of `C > 0` and arbitrary generating matrices `G_1, ..., G_s ∈ 𝔽₂^{m × m}` satisfying
`R_{m,r}(G) ≤ C * r * log₂(m + 1)` for all `m, r ≥ 1` holds IF AND ONLY IF `s ≤ 2`. -/
theorem sharp_dichotomy_arbitrary (s : ℕ) (hs : 1 ≤ s) :
    (∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∃ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
      ∀ r : ℕ, 1 ≤ r → rankDeficiency G r ≤ C * (r : ℝ) * log2 ((m : ℝ) + 1)) ↔ s ≤ 2 := by
  constructor
  · rintro ⟨C, _, hbound⟩
    by_contra hgt
    push_neg at hgt
    obtain ⟨m, hm, r, hr, hviol⟩ := disproof_for_dim_ge_three s hgt C
    obtain ⟨G, hG⟩ := hbound m hm
    linarith [hG r hr, hviol G]
  · intro hs2
    obtain ⟨C, hC, hbound⟩ := (sharp_dichotomy s hs).mpr hs2
    refine ⟨C, hC, fun m hm => ?_⟩
    obtain ⟨G, _, hG⟩ := hbound m hm
    exact ⟨G, hG⟩

/-- Direct refutation of the all-dimension uniform linear-in-`r` rank-deficiency conjecture. -/
theorem not_exists_uniform_linear_bound :
    ¬ (∀ s : ℕ, 1 ≤ s → ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∃ G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2),
      ∀ r : ℕ, 1 ≤ r → rankDeficiency G r ≤ C * (r : ℝ) * log2 ((m : ℝ) + 1)) := by
  intro hall
  have h3 := (sharp_dichotomy_arbitrary 3 (by omega)).mp (hall 3 (by omega))
  omega

end SolveAll.LinearScramblingRankDeficiency
