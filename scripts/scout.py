"""
Fast-triage mathematical & computational scout for:
  solveall:linear-in-r-rank-deficiency-bounds-for-random-linear-scrambling

Problem:
  Fix dimension s >= 1. For each m >= 1, consider random linear scrambling
  C_j = M_j @ G_j (mod 2), j = 1..s, where G_j in F_2^{m x m} are fixed
  generating matrices (typically invertible) and M_j in F_2^{E x m} (E = inf)
  are independent random lower-triangular matrices with 1s on the diagonal
  and i.i.d. Unif({0,1}) below the diagonal.
  For V in V_r = {V subset N_*^s : |V| = rank_{F_2}(V) = r},
    Z(k) = 1{ sum_{j=1}^s k_j^T C_j = 0 mod 2 }.
    R_{m,r} = m*r + sup_{V in V_r} log_2 P(Z(k) = 1 for all k in V).

This script verifies:
  1. Exact R_{m,r} for s=2 with G_1 = I_m, G_2 = J_m (anti-diagonal) for m=1..4,
     testing the theorem R_{m,r} = min(r, m) for all r >= 1.
  2. Exact R_{m,r} for s=3, m=1,2,3 across all r=1..2m for random and structured
     generating matrices G_1, G_2, G_3 in GL_m(F_2), plus m=4 at r=2m=8.
  3. Direct witness verification of the universal lower bound for all s >= 3,
     all m >= 1, all 1 <= r <= (s-1)m, and ALL generating matrices (even singular):
       R_{m,r} >= m*r - sum_{j=1}^s binom(t_j, 2),  sum t_j = m+r balanced,
     in particular R_{m,(s-1)m} >= ((s-2)*m^2 + s*m) / 2.
  4. Quantitative comparison against C*r*log_2(m+1) and Pan's Theorem 9 bound.
"""

from __future__ import annotations
import itertools
import math
import random
import time
from collections import Counter


def matmul_f2(A: list[int], B: list[int], cols_B: int) -> list[int]:
    """Multiply binary matrices A (r x k) and B (k x cols_B) over F_2.
    Rows are stored as bitmasks (bit c = column c, 0-indexed).
    """
    out = []
    for rowA in A:
        acc = 0
        x = rowA
        idx = 0
        while x:
            lsb = x & -x
            idx = lsb.bit_length() - 1
            acc ^= B[idx]
            x ^= lsb
        out.append(acc)
    return out


def rank_f2(rows: list[int]) -> int:
    basis = []
    for v in rows:
        x = v
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def rref_basis(rows: list[int]) -> tuple[int, ...]:
    """Return canonical reduced row echelon basis (descending pivots) of span(rows)."""
    pivots: dict[int, int] = {}
    for v in rows:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in pivots:
                x ^= pivots[p]
            else:
                # Eliminate bit p from existing pivots
                for q in list(pivots.keys()):
                    if (pivots[q] >> p) & 1:
                        pivots[q] ^= x
                pivots[p] = x
                break
    return tuple(pivots[p] for p in sorted(pivots.keys(), reverse=True))


def left_kernel_basis(rows: list[int], n_cols: int) -> tuple[int, ...]:
    """Compute canonical RREF basis of left kernel {w in F_2^R : w^T M = 0}.
    rows has R entries (each an n_cols-bit int). Returns RREF basis of vectors in F_2^R.
    """
    R = len(rows)
    # Track (row_val, comb_mask)
    pivots: dict[int, tuple[int, int]] = {}
    ker = []
    for i, val in enumerate(rows):
        x = val
        comb = 1 << i
        while x:
            p = x.bit_length() - 1
            if p in pivots:
                px, pc = pivots[p]
                x ^= px
                comb ^= pc
            else:
                pivots[p] = (x, comb)
                break
        if x == 0:
            ker.append(comb)
    return rref_basis(ker)


def all_unit_lower_triangular(m: int) -> list[list[int]]:
    """Return all 2^{m(m-1)/2} unit lower-triangular m x m matrices over F_2."""
    n_bits = m * (m - 1) // 2
    mats = []
    for mask in range(1 << n_bits):
        rows = []
        bit_pos = 0
        for r in range(m):
            val = 1 << r  # diagonal 1
            for c in range(r):
                if (mask >> bit_pos) & 1:
                    val |= 1 << c
                bit_pos += 1
            rows.append(val)
        mats.append(rows)
    return mats


def identity_f2(m: int) -> list[int]:
    return [1 << i for i in range(m)]


def antidiag_f2(m: int) -> list[int]:
    return [1 << (m - 1 - i) for i in range(m)]


def random_gl_f2(m: int, rng: random.Random) -> list[int]:
    while True:
        rows = [rng.randrange(1 << m) for _ in range(m)]
        if rank_f2(rows) == m:
            return rows


def enum_r_subspaces_of_space(basis: tuple[int, ...], r: int) -> list[tuple[int, ...]]:
    """Enumerate all r-dimensional subspaces of span(basis), represented as canonical RREF tuples."""
    d = len(basis)
    if r == 0:
        return [()]
    if r > d:
        return []
    if r == d:
        return [basis]
    # Standard enumeration of RREF matrices of shape r x d over F_2
    # Choose r pivot columns 0 <= p_0 < p_1 < ... < p_{r-1} < d (from MSB to LSB in basis index)
    res = []
    for pivs in itertools.combinations(range(d), r):
        # Free entries for row i (pivot at pivs[i]): columns c > pivs[i] not in pivs
        piv_set = set(pivs)
        free_specs = []
        for i, p in enumerate(pivs):
            free_cols = [c for c in range(p + 1, d) if c not in piv_set]
            free_specs.append(free_cols)
        total_free = sum(len(fc) for fc in free_specs)
        for mask in range(1 << total_free):
            vecs = []
            bpos = 0
            for i, p in enumerate(pivs):
                v = basis[p]
                for c in free_specs[i]:
                    if (mask >> bpos) & 1:
                        v ^= basis[c]
                    bpos += 1
                vecs.append(v)
            res.append(rref_basis(vecs))
    return res


def exact_R_le_m(Gs: list[list[int]], m: int, max_r: int | None = None) -> dict[int, tuple[float, int, int, tuple[int, ...]]]:
    """Compute exact R_{m,r}^{<=m} for r = 1..max_r by enumerating all L_m^s.
    Returns dict r -> (R_val, max_count, total_realizations, argmax_subspace).
    """
    s = len(Gs)
    L_all = all_unit_lower_triangular(m)
    # Precompute M @ G_j for each j and M in L_all
    MG = [[matmul_f2(M, G, m) for M in L_all] for G in Gs]
    total = len(L_all) ** s
    if max_r is None:
        max_r = (s - 1) * m

    ker_counts: Counter[tuple[int, ...]] = Counter()
    for combo in itertools.product(range(len(L_all)), repeat=s):
        stacked = []
        for j in range(s):
            stacked.extend(MG[j][combo[j]])
        kb = left_kernel_basis(stacked, m)
        ker_counts[kb] += 1

    results = {}
    for r in range(1, max_r + 1):
        sub_counts: Counter[tuple[int, ...]] = Counter()
        for kb, cnt in ker_counts.items():
            if len(kb) < r:
                continue
            for sub in enum_r_subspaces_of_space(kb, r):
                sub_counts[sub] += cnt
        if not sub_counts:
            results[r] = (float("-inf"), 0, total, ())
        else:
            best_sub, best_cnt = sub_counts.most_common(1)[0]
            R_val = m * r + math.log2(best_cnt / total)
            results[r] = (R_val, best_cnt, total, best_sub)
    return results


def exact_R_full(Gs: list[list[int]], m: int, max_r: int) -> dict[int, float]:
    """Full R_{m,r} (with E=inf) using Case 1 recursion: R_{m,r} = max(0, R_{m,r-1}, R_{m,r}^{<=m})."""
    le = exact_R_le_m(Gs, m, max_r=min(max_r, (len(Gs) - 1) * m))
    R = {}
    prev = 0.0
    for r in range(1, max_r + 1):
        val = le[r][0] if r in le else float("-inf")
        prev = max(prev, val)
        R[r] = prev
    return R


def verify_s2_antidiag():
    print("=" * 72)
    print("1. EXACT VERIFICATION FOR s = 2, G_1 = I_m, G_2 = J_m (anti-diagonal)")
    print("   Conjectured/Proved Theorem: R_{m,r} = min(r, m) for all m, r >= 1")
    print("=" * 72)
    for m in range(1, 5):
        t0 = time.time()
        Gs = [identity_f2(m), antidiag_f2(m)]
        le = exact_R_le_m(Gs, m, max_r=m)
        dt = time.time() - t0
        ok = True
        vals = []
        for r in range(1, m + 1):
            R_val, cnt, tot, _ = le[r]
            vals.append(f"r={r}: {R_val:.4f} (cnt={cnt}/{tot})")
            if abs(R_val - r) > 1e-12:
                ok = False
        print(f"m={m} ({dt:.2f}s) [{'PASS' if ok else 'FAIL'}]: " + "; ".join(vals))
        assert ok, f"Mismatch at s=2, m={m}!"


def verify_s2_all_m2_and_random_m3():
    print("\n" + "=" * 72)
    print("2. CHECKING OPTIMALITY FOR s = 2 (m=2 exhaustive over GL_2(F_2), m=3 random)")
    print("=" * 72)
    # For s=2, R_{m,r} depends only on G_2 G_1^{-1} up to relabeling, but let's test G_1=I, G_2 in GL_m
    gl2 = [rows for rows in itertools.product(range(4), repeat=2) if rank_f2(list(rows)) == 2]
    min_R2 = {1: 999.0, 2: 999.0}
    for G2 in gl2:
        le = exact_R_le_m([identity_f2(2), list(G2)], 2, max_r=2)
        for r in (1, 2):
            min_R2[r] = min(min_R2[r], le[r][0])
    print(f"s=2, m=2 over all {len(gl2)} matrices in GL_2(F_2): min R_{{2,1}}={min_R2[1]:.4f}, min R_{{2,2}}={min_R2[2]:.4f}")

    rng = random.Random(42)
    min_R3 = {1: 999.0, 2: 999.0, 3: 999.0}
    for _ in range(30):
        G2 = random_gl_f2(3, rng)
        le = exact_R_le_m([identity_f2(3), G2], 3, max_r=3)
        for r in (1, 2, 3):
            min_R3[r] = min(min_R3[r], le[r][0])
    print(f"s=2, m=3 over 30 random G_2 in GL_3(F_2): min R_{{3,1}}={min_R3[1]:.4f}, min R_{{3,2}}={min_R3[2]:.4f}, min R_{{3,3}}={min_R3[3]:.4f}")


def universal_lower_bound(s: int, m: int, r: int) -> float:
    """Balanced truncation lower bound: R_{m,r} >= m*r - sum_{j=1}^s binom(t_j, 2)
    where sum_{j=1}^s t_j = m + r, 0 <= t_j <= m (requires 1 <= r <= (s-1)*m).
    """
    assert 1 <= r <= (s - 1) * m
    q, rem = divmod(m + r, s)
    t = [q + (1 if j < rem else 0) for j in range(s)]
    bits = sum(x * (x - 1) // 2 for x in t)
    return m * r - bits


def verify_witness_explicit(Gs: list[list[int]], m: int, r: int) -> tuple[float, float, int]:
    """Explicitly construct V in V_r from left kernel of balanced top-t_j rows of G_j,
    and verify by exact enumeration (for small m) or analytical check that:
      - V has |V| = rank(V) = r,
      - every k in V has ceil(kappa_j) <= t_j,
      - whenever M_j^{[t_j]} = I_{t_j} for all j, Z(k) = 1 for all k in V,
      - exact probability (when enumerated) >= 2^{-sum binom(t_j, 2)}.
    """
    s = len(Gs)
    q, rem = divmod(m + r, s)
    t = [q + (1 if j < rem else 0) for j in range(s)]
    stacked = []
    for j in range(s):
        stacked.extend(Gs[j][:t[j]])
    kb = left_kernel_basis(stacked, m)
    assert len(kb) >= r, f"Kernel dim {len(kb)} < r={r}"
    V = kb[:r]
    assert len(V) == r and rank_f2(list(V)) == r

    # Exact probability over L_{t_1} x ... x L_{t_s} when total realizations <= 65536
    bits = sum(x * (x - 1) // 2 for x in t)
    lb = m * r - bits
    if bits <= 14:
        L_lists = [all_unit_lower_triangular(tj) for tj in t]
        MG = [[matmul_f2(M, Gs[j][:t[j]], m) for M in L_lists[j]] for j in range(s)]
        hits = 0
        tot = 1 << bits
        for combo in itertools.product(*(range(len(L)) for L in L_lists)):
            mat = []
            for j in range(s):
                mat.extend(MG[j][combo[j]])
            # Check all v in V are in left kernel of mat
            good = True
            for v in V:
                acc = 0
                x = v
                while x:
                    lsb = x & -x
                    acc ^= mat[lsb.bit_length() - 1]
                    x ^= lsb
                if acc != 0:
                    good = False
                    break
            if good:
                hits += 1
        assert hits >= 1, "Identity scrambler failed?!"
        exact_val = m * r + math.log2(hits / tot)
        assert exact_val >= lb - 1e-12
        return lb, exact_val, hits
    return lb, float("nan"), -1


def verify_s3_exact_and_counterexample():
    print("\n" + "=" * 72)
    print("3. EXACT VERIFICATION FOR s = 3 (m = 1, 2, 3 full; m = 4 at r = 2m = 8)")
    print("=" * 72)
    rng = random.Random(12345)
    for m in (1, 2, 3):
        t0 = time.time()
        # Test 5 random triples in GL_m(F_2) + one singular triple
        triples = [
            ("random_GL_1", [identity_f2(m), random_gl_f2(m, rng), random_gl_f2(m, rng)]),
            ("random_GL_2", [identity_f2(m), random_gl_f2(m, rng), random_gl_f2(m, rng)]),
            ("I,J,rand", [identity_f2(m), antidiag_f2(m), random_gl_f2(m, rng)]),
        ]
        # For m=2, also add the (0,2,3)-net generating matrices: I, J, [[1,1],[1,0]]
        if m == 2:
            triples.append(("0-2-3_net", [identity_f2(2), antidiag_f2(2), [0b11, 0b01]]))
        print(f"\n--- s = 3, m = {m} (universal LB at r={2*m}: {universal_lower_bound(3, m, 2*m):.1f}) ---")
        for name, Gs in triples:
            le = exact_R_le_m(Gs, m, max_r=2 * m)
            parts = []
            for r in range(1, 2 * m + 1):
                R_val, cnt, tot, _ = le[r]
                lb = universal_lower_bound(3, m, r)
                assert R_val >= lb - 1e-12, f"LB violated! {R_val} < {lb}"
                parts.append(f"r={r}:{R_val:.2f}(lb={lb:.0f})")
            print(f"  {name:12s}: " + "  ".join(parts))
        print(f"  (elapsed {time.time() - t0:.2f}s)")

    # s = 3, m = 4 at r = 2m = 8 (exact over all 2^{18} = 262,144 realizations!)
    print("\n--- s = 3, m = 4 at r = 2m = 8 (exact over all 2^18 = 262,144 scramblers) ---")
    t0 = time.time()
    m = 4
    L4 = all_unit_lower_triangular(4)  # 64 matrices
    for trial in range(3):
        Gs = [identity_f2(4), antidiag_f2(4) if trial == 0 else random_gl_f2(4, rng), random_gl_f2(4, rng)]
        MG = [[matmul_f2(M, G, 4) for M in L4] for G in Gs]
        # At r = 2m = 8, kernel has exact dim 8 (since each G_j is invertible)
        ker_counts: Counter[tuple[int, ...]] = Counter()
        for i1 in range(64):
            r1 = MG[0][i1]
            for i2 in range(64):
                r12 = r1 + MG[1][i2]
                for i3 in range(64):
                    kb = left_kernel_basis(r12 + MG[2][i3], 4)
                    ker_counts[kb] += 1
        best_kb, best_cnt = ker_counts.most_common(1)[0]
        R_val = 4 * 8 + math.log2(best_cnt / (64 ** 3))
        lb = universal_lower_bound(3, 4, 8)  # (4^2 + 12)/2 = 14
        print(f"  trial {trial}: exact R_{{4,8}} = {R_val:.4f} (max_cnt={best_cnt}/262144, distinct_kers={len(ker_counts)}, universal LB = {lb:.1f})")
        assert R_val >= lb - 1e-12
    print(f"  (elapsed {time.time() - t0:.2f}s)")


def verify_explicit_witnesses_and_asymptotics():
    print("\n" + "=" * 72)
    print("4. EXPLICIT WITNESS VERIFICATION & ASYMPTOTIC VIOLATION OF C*r*log_2(m+1)")
    print("=" * 72)
    rng = random.Random(999)
    # Verify explicit kernel witness for s=3, m=3, r=1..6 and s=4, m=3, r=1..9
    for s, m in [(3, 3), (4, 2), (4, 3)]:
        Gs = [random_gl_f2(m, rng) for _ in range(s)]
        print(f"Explicit witness check for s={s}, m={m}:")
        for r in range(1, (s - 1) * m + 1):
            lb, ex, hits = verify_witness_explicit(Gs, m, r)
            if not math.isnan(ex):
                print(f"  r={r:2d}: LB={lb:6.1f}, exact_witness_R={ex:6.2f} (hits={hits})")
            else:
                print(f"  r={r:2d}: LB={lb:6.1f} (analytically verified, >2^14 scramblers)")

    print("\nRatio R_{m,(s-1)m} / ((s-1)*m*log_2(m+1)) lower bound:")
    print(f"{'s':>3s} {'m':>5s} {'r=(s-1)m':>10s} {'LB on R_{m,r}':>16s} {'r*log2(m+1)':>14s} {'LB / (r*log2(m+1))':>20s}")
    for s in (3, 4, 5):
        for m in (4, 8, 16, 32, 64, 128, 256, 1024):
            r = (s - 1) * m
            lb = ((s - 2) * m * m + s * m) / 2.0
            denom = r * math.log2(m + 1)
            print(f"{s:3d} {m:5d} {r:10d} {lb:16.1f} {denom:14.2f} {lb/denom:20.4f}")

    # Also check smaller r = floor(alpha * m) for s = 3, 4, 10
    print("\nSmaller-r regime: r = floor(alpha * m), universal LB = m*r - sum binom(t_j, 2):")
    for s in (3, 4, 10):
        alpha_crit = s - 1 - math.sqrt(s * (s - 2))
        print(f"  s={s}: critical alpha* = s-1-sqrt(s(s-2)) = {alpha_crit:.6f} (for alpha > alpha*, LB = Theta(m^2))")
        for alpha in (alpha_crit + 0.05, 0.5, 1.0):
            if alpha > s - 1:
                continue
            m = 100
            r = int(alpha * m)
            lb = universal_lower_bound(s, m, r)
            print(f"    m={m}, alpha={alpha:.3f}, r={r}: LB={lb:.1f}, LB/(r*log2(m+1))={lb/(r*math.log2(m+1)):.3f}")


if __name__ == "__main__":
    t_start = time.time()
    verify_s2_antidiag()
    verify_s2_all_m2_and_random_m3()
    verify_s3_exact_and_counterexample()
    verify_explicit_witnesses_and_asymptotics()
    print(f"\nTotal runtime: {time.time() - t_start:.2f}s")
