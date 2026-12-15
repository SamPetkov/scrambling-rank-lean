# Lean 4 formalization and scripts for the rank-deficiency dimension dichotomy under random linear scrambling

Companion repository for the preprint *A Sharp Dimension Dichotomy for Rank-Deficiency Bounds
under Random Linear Scrambling* (Samuil Petkov).

<!-- mathematical-illustration -->
## Why does a third coordinate change the odds of cancellation?

A digital net estimates an integral by averaging values at carefully spaced points. On those points a pattern of $+1$ and $-1$ signs can look exactly like a constant, so averaging fails to cancel it. Randomly scrambling the binary digits helps. But how often can $r$ independent patterns of this kind, called Walsh frequencies, **all** survive the same scramble?

For a net of $2^m$ points, each bit of rank deficiency doubles the worst joint survival probability relative to $2^{-mr}$. At $m=16$ and $r=8$, reading the bits forward in one coordinate and backward in the other costs exactly 8 bits. In three dimensions every design loses at least 44. Petkov answers Zexin Pan’s question for infinite-precision binary linear scrambling. A uniform bound of $C r \log_2(m+1)$ on the deficiency is achievable exactly in dimensions one and two.

![Two growing grids show a diagonal of lost bits in two dimensions and a triangular lower bound in three.](docs/intuition/motion.gif)

At $m=2r$, each bright square counts one bit of the exact deficiency for the identity and reversal pair or of the universal lower bound in three dimensions. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Contents

| File | What it is |
|---|---|
| `Proof.lean` | Self-contained Lean 4 formalization (3,346 lines). SHA-256 `c66a1732cbe38c49624022f5a41bde83f1fc27c6e31e33012e734d7b1e40a4d7`, as cited in the paper. |
| `CheckAxioms.lean` | Prints the axioms used by the main theorem. |
| `scripts/explore.py`, `scripts/scout.py` | Python scripts for the numerical checks in Section 5.3 of the paper (not formally verified). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lean 4.27.0 with Mathlib `v4.27.0` (commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`). |

## Main theorem

`SolveAll.LinearScramblingRankDeficiency.sharp_dichotomy` states Theorem 1.2 ((a)⇔(c)) of the
paper: for `s ≥ 1`, there exist a constant `C > 0` and, for every `m ≥ 1`, nonsingular generating
matrices `G_1, …, G_s` over `F_2` with `R_{m,r}(G) ≤ C · r · log₂(m + 1)` for all `r ≥ 1` if and
only if `s ≤ 2`. `sharp_dichotomy_arbitrary` is the same statement for arbitrary (possibly
singular) generating matrices (Theorem 1.2, (b)⇔(c)).

The file also proves the universal lower bounds of Theorem 1.3, the existence statements of
Corollary 1.4 (`disproof_for_dim_ge_three`, `disproof_linear_r_regime`), Theorem 1.6, and the
lemmas and propositions of Sections 2–4. The formalization covers square generating matrices
`G_j ∈ F_2^{m×m}` and infinite precision (`E = ∞`, via finite projective levels) only, and defines
its own base-2 logarithm `log2`. Remarks 1.1 and 1.5 of the paper, the parenthetical
specifications in Corollary 1.4 (`r = (s−1)m`, `m = 2^k − 1`, `r = Θ(log m)`), the identification
of `(I_m, J_m)` as a `(0,m,2)`-net, and the Python scripts are not formalized.

Note on comments: several comments and printed labels in `scripts/explore.py` call the regime
`1 ≤ r ≤ α·m` "Pan's Theorem 7 linear-r regime". That label is inaccurate: Pan's Theorem 7 is stated
for complete random designs, and neither his Theorem 7 nor his Theorem 10 involves a linear-`r`
regime (see Remark 1.5 of the paper). The same label in the header comment of `Proof.lean` and the
docstring of `disproof_linear_r_regime` was corrected on 2026-12-09 (see below). The formal
statements are not affected.

## Checking

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Expected axiom output: `[propext, Classical.choice, Quot.sound]`. Apart from one occurrence of the
word `sorry` in the header comment, the file contains no `sorry`, `admit`, `axiom`,
`native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`.

This repository is not registered on the Palomar registry.

## AI use

The formalization, scripts and paper were produced by Google Gemini 4 Neon (via Google
Antigravity agents) under the author's direction; Anthropic Claude was used for read-only audits
and for applying the resulting corrections. See the AI-use statement in the paper.

## Changes from the pipeline's original file

Only comment lines of `Proof.lean` were edited (2026-12-09): the header and docstrings were corrected to match the paper. No Lean code changed. The pipeline's original file had SHA-256 `0e579b40a755610605e7e220d44855865c66cd46badba4a400e73bb0f3daaafb`.
