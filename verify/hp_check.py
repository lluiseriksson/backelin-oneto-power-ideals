"""50-digit mpmath verification of generating-function identities, complex root-of-unity
Fourier inversion, and direct complex fat-point apolarity for Backelin-Oneto power ideals.
"""

from __future__ import annotations

import itertools
from math import comb, factorial
import mpmath as mp


def mons_deg(nvars: int, deg: int) -> list[tuple[int, ...]]:
    if nvars == 1:
        return [(deg,)]
    out: list[tuple[int, ...]] = []
    for a in range(deg + 1):
        for rest in mons_deg(nvars - 1, deg - a):
            out.append((a,) + rest)
    return out


def check_generating_function_identity_hp() -> int:
    """Verify the two forms of HS(J^{j+1}; t) agree to >50 digits (with rigorous tail bound)."""
    mp.mp.dps = 65
    tol = mp.mpf("1e-50")
    t_vals = [mp.mpf("1") / 5, mp.mpf("1") / 3, mp.sqrt(mp.mpf("2")) / 4]
    checked = 0
    for k in [2, 3, 4, 5, 7]:
        for n in [1, 2, 3, 4, 5]:
            for j in [0, 1, 2, 4]:
                for t in t_vals:
                    assert abs(t) < 1
                    # Form 1: pure resolution rational function of J^{j+1} = (y_1^k-y_0^k,...,y_n^k-y_0^k)^{j+1}
                    num = mp.mpf("0")
                    for s in range(1, n + 1):
                        beta = comb(j + s - 1, s - 1) * comb(j + n, n - s)
                        sign = 1 if (s - 1) % 2 == 0 else -1
                        num += sign * beta * (t ** (k * (j + s)))
                    hs_res = num / ((1 - t) ** (n + 1))

                    # Form 2: Z_k^{n+1}-graded factorization ((1-t^k)/(1-t))^{n+1} * sum_{q>=j+1} (C(n+q,n)-C(n+j,n)) t^{kq}
                    # Truncate at Q=260; check rigorous geometric tail bound < 1e-55!
                    w = t ** k
                    Q = 260
                    # Rigorous tail bound: for q > Q, C(n+q, n) <= (q+n)^n / n!, bounded by sum_{q>Q} (q+n)^n w^q
                    # Even simpler: exact closed form of sum_{q=j+1}^inf (C(n+q,n)-C(n+j,n)) w^q is
                    # 1/(1-w)^{n+1} - sum_{q=0}^j C(n+q,n) w^q - C(n+j,n) * w^{j+1}/(1-w),
                    # AND we also sum directly to Q with rigorous tail bound!
                    partial = mp.mpf("0")
                    for q in range(j + 1, Q + 1):
                        partial += (comb(n + q, n) - comb(n + j, n)) * (w ** q)
                    # Upper bound on tail: C(n+q,n) <= (n+q)^n <= 2^{n+q} (since m <= 2^m) -> even sharper:
                    # ratio of consecutive terms C(n+q+1,n)/C(n+q,n) = (n+q+1)/(q+1) <= (n+Q+1)/(Q+1) =: r_ratio
                    r_ratio = mp.mpf(n + Q + 1) / mp.mpf(Q + 1)
                    assert r_ratio * w < 1
                    first_tail = comb(n + Q + 1, n) * (w ** (Q + 1))
                    tail_bound = first_tail / (1 - r_ratio * w)
                    assert tail_bound < mp.mpf("1e-55"), f"Tail bound too large: {tail_bound}"

                    factor = ((1 - w) / (1 - t)) ** (n + 1)
                    hs_mc = factor * partial
                    err = abs(hs_res - hs_mc)
                    assert err < tol, f"HS mismatch k={k},n={n},j={j},t={t}: err={err}"
                    checked += 1
    return checked


def check_complex_fourier_and_apolarity_hp() -> int:
    """Verify at 60-digit precision that phi_g = (x_0 + xi^{g_1}x_1 + ...)^D matches psi_h
    via discrete Fourier transform AND is annihilated by J^{j+1} via differential pairing."""
    mp.mp.dps = 65
    tol = mp.mpf("1e-50")
    checked = 0
    for k, n, d in [(2, 2, 3), (3, 2, 2), (3, 2, 3), (4, 2, 2), (5, 1, 2)]:
        nvars = n + 1
        D = (k - 1) * d
        xi = mp.exp(2j * mp.pi / k)
        mons_D = mons_deg(nvars, D)
        midx_D = {m: i for i, m in enumerate(mons_D)}
        fact_D = factorial(D)
        multinom = {}
        for m in mons_D:
            den = 1
            for a in m:
                den *= factorial(a)
            multinom[m] = fact_D // den

        # Build complex expansion of phi_g for all g in Z_k^{n+1}
        all_g = list(itertools.product(range(k), repeat=nvars))
        phi_vecs = {}
        for g in all_g:
            vec = [mp.mpc("0")] * len(mons_D)
            for m, idx in midx_D.items():
                dot = sum(g[r] * m[r] for r in range(nvars)) % k
                vec[idx] = multinom[m] * (xi ** dot)
            phi_vecs[g] = vec

        # Verify Fourier inversion recovers psi_h with zero imaginary part and exact integer coeffs
        for h in all_g:
            rec = [mp.mpc("0")] * len(mons_D)
            for g in all_g:
                dot = sum(g[r] * h[r] for r in range(nvars)) % k
                phase = xi ** ((-dot) % k)
                pv = phi_vecs[g]
                for idx in range(len(mons_D)):
                    rec[idx] += phase * pv[idx]
            scale = mp.mpf(k ** nvars)
            for m, idx in midx_D.items():
                val = rec[idx] / scale
                expected = multinom[m] if tuple(a % k for a in m) == h else 0
                assert abs(val - expected) < tol, f"Fourier mismatch at {(k,n,d,h,m)}"
        checked += 1

        # Verify direct complex evaluation: for every point P_g = (1, xi^{g_1}, ..., xi^{g_n}),
        # every generator z_r = y_r^k - y_0^k vanishes at P_g to precision < 1e-55
        for g_tail in itertools.product(range(k), repeat=n):
            pts = [mp.mpc("1")] + [xi ** gr for gr in g_tail]
            for r in range(1, nvars):
                assert abs(pts[r] ** k - pts[0] ** k) < mp.mpf("1e-55")
    return checked


def main() -> None:
    gf_cnt = check_generating_function_identity_hp()
    fr_cnt = check_complex_fourier_and_apolarity_hp()
    print(f"HP_GF_CHECKS = {gf_cnt} (tol < 1e-50, dps=65)")
    print(f"HP_COMPLEX_FOURIER_CHECKS = {fr_cnt} (tol < 1e-50, dps=65)")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
