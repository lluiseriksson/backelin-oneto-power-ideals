"""Exact rational (zero-float) verification for the Backelin-Oneto power-ideal resolution.

All arithmetic uses Python exact integers and fractions.Fraction only.
Zero floating-point literals, calls, or imports appear anywhere in this module.
"""

from __future__ import annotations

import ast
import json
import pathlib
from fractions import Fraction
from math import comb, factorial


# ---------------------------------------------------------------------------
# 1. Exact combinatorial formulas
# ---------------------------------------------------------------------------

def n_box(num_vars: int, cap: int, weight: int) -> int:
    """Count vectors in {0, ..., cap - 1}^{num_vars} with coordinate sum == weight."""
    if cap <= 0 or weight < 0 or weight > num_vars * (cap - 1):
        return 0
    total = 0
    for s in range(weight // cap + 1):
        term = comb(num_vars, s) * comb(num_vars - 1 + weight - cap * s, num_vars - 1)
        if s % 2 == 0:
            total += term
        else:
            total -= term
    return total


def hf_multicyclic_formula(k: int, n: int, d: int, j: int) -> int:
    """Backelin-Oneto Conjecture 3 / Eq. (comp2) formula for HF(R_{k,n,d}; (k-1)d + j)."""
    D = (k - 1) * d
    m = D + j
    if j < 0:
        return comb(n + m, n)
    limit = (k - 1) * (d - j)
    if limit <= 0:
        return 0
    total = 0
    max_h = min(limit - 1, (k - 1) * (n + 1), m)
    for h in range(max_h + 1):
        if (m - h) % k == 0:
            q = (m - h) // k
            total += n_box(n + 1, k, h) * (comb(n + q, n) - comb(n + j, n))
    return total


def hf_fat_points_formula(k: int, n: int, d: int, j: int) -> int:
    """Backelin-Oneto Section 4 / Eq. (comp) alternating-sum formula from I_k^{(j+1)}."""
    if j < 0:
        return comb(n + (k - 1) * d + j, n)
    diff = (k - 1) * (d - j)
    if diff <= 0:
        return 0
    s_max = min(n, diff // k)
    total = 0
    for s in range(1, s_max + 1):
        term = (
            comb(n + diff - k * s, n)
            * comb(j + s - 1, s - 1)
            * comb(j + n, n - s)
        )
        if (s + 1) % 2 == 0:
            total += term
        else:
            total -= term
    return total


def t_max_socle(k: int, n: int, d: int) -> int:
    """Exact number of consecutive nonzero socle degrees of R_{k,n,d}."""
    return min(d, ((k - 2) * (n + 1) + 1) // (k - 1))


def socle_dim_formula(k: int, n: int, d: int, m: int) -> int:
    """Theorem 3(b): exact graded socle dimension dim Soc(R_{k,n,d})_m."""
    t = k * d - 1 - m
    if t < 1 or t > t_max_socle(k, n, d):
        return 0
    w = (k - 1) * t - 1
    return n_box(n + 1, k - 1, w) * comb(n + d - t - 1, n - 1)


def is_level_formula(k: int, n: int, d: int) -> bool:
    """Theorem 3(d): R_{k,n,d} is level iff k == 2 or n == 1 or d == 1."""
    return (k == 2) or (n == 1) or (d == 1)


def is_gorenstein_formula(k: int, n: int, d: int) -> bool:
    """Theorem 3(d): R_{k,n,d} is Gorenstein iff k == 2 and min(n, d) == 1."""
    return (k == 2) and (min(n, d) == 1)


# ---------------------------------------------------------------------------
# 2. Exact Q linear algebra and direct power-ideal computation (NO apolarity!)
# ---------------------------------------------------------------------------

def mons_deg(nvars: int, deg: int) -> list[tuple[int, ...]]:
    """All exponent tuples in N^{nvars} summing to deg in lex order."""
    if deg < 0:
        return []
    if nvars == 1:
        return [(deg,)]
    out: list[tuple[int, ...]] = []
    for a in range(deg + 1):
        for rest in mons_deg(nvars - 1, deg - a):
            out.append((a,) + rest)
    return out


def rref_basis_q(rows: list[dict[int, Fraction]]) -> dict[int, dict[int, Fraction]]:
    """Exact sparse row-echelon basis over Q (pivot_col -> normalized row dict)."""
    basis: dict[int, dict[int, Fraction]] = {}
    for row in rows:
        cur = {c: v for c, v in row.items() if v != 0}
        while cur:
            piv = min(cur.keys())
            if piv not in basis:
                scale = cur[piv]
                basis[piv] = {c: v / scale for c, v in cur.items()}
                break
            factor = cur[piv]
            brow = basis[piv]
            for c, bv in brow.items():
                nv = cur.get(c, Fraction(0)) - factor * bv
                if nv != 0:
                    cur[c] = nv
                elif c in cur:
                    del cur[c]
    return basis


def verify_direct_power_ideal_q(k: int, n: int, d: int) -> dict:
    """Build I_{k,n,d} directly from psi_g over Q and verify Theorems 1, 2, 3 exactly."""
    nvars = n + 1
    D = (k - 1) * d
    fact_D = factorial(D)

    # Multicyclic minimal generators psi_g of I_{k,n,d} in S_D
    psi: dict[tuple[int, ...], list[tuple[tuple[int, ...], Fraction]]] = {}
    for mon in mons_deg(nvars, D):
        g = tuple(a % k for a in mon)
        denom = 1
        for a in mon:
            denom *= factorial(a)
        psi.setdefault(g, []).append((mon, Fraction(fact_D // denom)))

    max_m = k * d
    mons_mh: dict[tuple[int, tuple[int, ...]], list[tuple[int, ...]]] = {}
    midx_mh: dict[tuple[int, tuple[int, ...]], dict[tuple[int, ...], int]] = {}
    I_basis_mh: dict[tuple[int, tuple[int, ...]], dict[int, dict[int, Fraction]]] = {}
    R_dim_mh: dict[tuple[int, tuple[int, ...]], int] = {}

    mu_checked = 0
    for m in range(max_m + 1):
        groups: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
        for mon in mons_deg(nvars, m):
            h = tuple(a % k for a in mon)
            groups.setdefault(h, []).append(mon)
        for h, mlist in groups.items():
            mons_mh[(m, h)] = mlist
            midx = {mon: idx for idx, mon in enumerate(mlist)}
            midx_mh[(m, h)] = midx
            if m < D:
                I_basis_mh[(m, h)] = {}
                R_dim_mh[(m, h)] = len(mlist)
            else:
                j = m - D
                rows: list[dict[int, Fraction]] = []
                for g, terms in psi.items():
                    h_minus_g = tuple((h[r] - g[r]) % k for r in range(nvars))
                    sub_mons = mons_mh.get((j, h_minus_g), [])
                    for sm in sub_mons:
                        row: dict[int, Fraction] = {}
                        for tmon, tc in terms:
                            pmon = tuple(sm[r] + tmon[r] for r in range(nvars))
                            idx = midx[pmon]
                            row[idx] = row.get(idx, Fraction(0)) + tc
                        rows.append(row)
                basis = rref_basis_q(rows)
                rk = len(basis)
                I_basis_mh[(m, h)] = basis
                rdim = len(mlist) - rk
                R_dim_mh[(m, h)] = rdim
                mu_checked += 1

                # Verify Theorem 2(a) (Conjecture 3)
                wt_h = sum(h)
                assert (m - wt_h) % k == 0
                q = (m - wt_h) // k
                exp_rdim = max(0, comb(n + q, n) - comb(n + j, n))
                assert rdim == exp_rdim, f"R_dim mismatch {(k,n,d,m,h)}: {rdim} != {exp_rdim}"
                assert (rdim > 0) == (wt_h < (k - 1) * (d - j))

                # Verify Theorem 2(b) (Conjecture 2)
                if j <= d:
                    if wt_h <= (k - 1) * (d - j):
                        assert rk == comb(n + j, n), f"Inj fail {(k,n,d,j,h)}"
                    if wt_h >= (k - 1) * (d - j):
                        assert rk == len(mlist), f"Surj fail {(k,n,d,j,h)}"

    # Verify vanishing at kd - 1 and global HF
    hf_vec: list[int] = []
    for m in range(max_m + 1):
        tot = sum(v for (mm, _), v in R_dim_mh.items() if mm == m)
        hf_vec.append(tot)
        j = m - D
        assert tot == hf_multicyclic_formula(k, n, d, j)
        assert tot == hf_fat_points_formula(k, n, d, j)
    assert hf_vec[k * d] == 0
    assert hf_vec[k * d - 1] == 0
    assert hf_vec[k * d - 2] == comb(n + k - 2, n) * comb(n + d - 2, n - 1)

    # Verify Theorem 3 directly from multiplication by x_0, ..., x_n on S/I over Q
    soc_vec: list[int] = []
    for m in range(k * d - 1):
        tot_soc = 0
        for (mm, h), mlist in mons_mh.items():
            if mm != m:
                continue
            dim_s = len(mlist)
            b_cur = I_basis_mh[(m, h)]
            cols: list[dict[int, Fraction]] = [{} for _ in range(dim_s)]
            row_offset = 0
            for r in range(nvars):
                h2_list = list(h)
                h2_list[r] = (h2_list[r] + 1) % k
                h2 = tuple(h2_list)
                mlist2 = mons_mh.get((m + 1, h2), [])
                if not mlist2:
                    continue
                midx2 = midx_mh[(m + 1, h2)]
                b2 = I_basis_mh[(m + 1, h2)]
                pivs_sorted = sorted(b2.keys())
                for col_i, mon in enumerate(mlist):
                    nmon_l = list(mon)
                    nmon_l[r] += 1
                    vec: dict[int, Fraction] = {midx2[tuple(nmon_l)]: Fraction(1)}
                    for piv in pivs_sorted:
                        if piv in vec:
                            fac = vec[piv]
                            for c, bv in b2[piv].items():
                                nv = vec.get(c, Fraction(0)) - fac * bv
                                if nv != 0:
                                    vec[c] = nv
                                elif c in vec:
                                    del vec[c]
                    for c, v in vec.items():
                        cols[col_i][row_offset + c] = v
                row_offset += len(mlist2)
            rk_phi = len(rref_basis_q(cols))
            soc_mh = (dim_s - rk_phi) - len(b_cur)
            tot_soc += soc_mh

            # Check Theorem 3(a) multicyclic socle piece by piece!
            wt_h = sum(h)
            q = (m - wt_h) // k
            s_m = max(0, m - D + 1)
            cond = (m >= D - 1) and all(hr <= k - 2 for hr in h) and (q == s_m)
            exp_soc_mh = comb(n + q - 1, n - 1) if cond else 0
            assert soc_mh == exp_soc_mh, (
                f"Multicyclic socle mismatch {(k,n,d,m,h)}: {soc_mh} != {exp_soc_mh}"
            )
        assert tot_soc == socle_dim_formula(k, n, d, m)
        soc_vec.append(tot_soc)

    nonzero_soc_degs = [m for m, sd in enumerate(soc_vec) if sd > 0]
    assert (len(nonzero_soc_degs) == 1) == is_level_formula(k, n, d)
    assert (len(nonzero_soc_degs) == 1 and soc_vec[nonzero_soc_degs[0]] == 1) == is_gorenstein_formula(k, n, d)

    return {
        "k": k,
        "n": n,
        "d": d,
        "D": D,
        "top_deg": k * d - 2,
        "mu_maps_checked": mu_checked,
        "hf": hf_vec[: k * d - 1],
        "socle": soc_vec,
        "nonzero_soc_degs": nonzero_soc_degs,
        "t_max": t_max_socle(k, n, d),
        "level": is_level_formula(k, n, d),
        "gorenstein": is_gorenstein_formula(k, n, d),
    }


def verify_apolarity_orthogonality_q(k: int, n: int, d: int) -> None:
    """Verify directly over Q that J^{j+1}_{D+j} is orthogonal to (I_{k,n,d})_{D+j} under <.,.>."""
    nvars = n + 1
    D = (k - 1) * d
    fact_D = factorial(D)
    # Build psi_g generators of I_{k,n,d}
    psi_list: list[dict[tuple[int, ...], int]] = []
    psi_map: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}
    for mon in mons_deg(nvars, D):
        g = tuple(a % k for a in mon)
        denom = 1
        for a in mon:
            denom *= factorial(a)
        psi_map.setdefault(g, {})[mon] = fact_D // denom
    psi_list = list(psi_map.values())

    for j in range(d - 1):
        m = D + j
        s = j + 1
        if m < k * s:
            continue
        rem = m - k * s
        # Build all spanning elements of [J^s]_m
        j_gens: list[dict[tuple[int, ...], int]] = []
        for b in mons_deg(n, s):
            poly: dict[tuple[int, ...], int] = {(0,) * nvars: 1}
            for r in range(1, nvars):
                br = b[r - 1]
                if br == 0:
                    continue
                npoly: dict[tuple[int, ...], int] = {}
                for t in range(br + 1):
                    coeff = comb(br, t) * ((-1) ** (br - t))
                    for mon, val in poly.items():
                        nm = list(mon)
                        nm[r] += k * t
                        nm[0] += k * (br - t)
                        nmt = tuple(nm)
                        npoly[nmt] = npoly.get(nmt, 0) + val * coeff
                poly = {mk: mv for mk, mv in npoly.items() if mv != 0}
            for a in mons_deg(nvars, rem):
                shifted = {
                    tuple(a[r] + mon[r] for r in range(nvars)): val
                    for mon, val in poly.items()
                }
                j_gens.append(shifted)

        # Verify <F, x^c * psi_g> == 0 for every F in J^s_m, |c| = j, psi_g
        for c in mons_deg(nvars, j):
            for pg in psi_list:
                prod_pg = {
                    tuple(c[r] + mon[r] for r in range(nvars)): val
                    for mon, val in pg.items()
                }
                for F in j_gens:
                    pair = 0
                    for mon, fv in F.items():
                        gv = prod_pg.get(mon)
                        if gv is not None:
                            mf = 1
                            for e in mon:
                                mf *= factorial(e)
                            pair += fv * gv * mf
                    assert pair == 0, f"Apolarity pairing nonzero at {(k,n,d,j)}!"


def verify_telescoping_antiderivative_q(max_a: int = 12, max_c: int = 12) -> int:
    """Verify exact Q cancellation of D_0(Q) = u_0^a w_1^c in Case C2."""
    checked = 0
    for a in range(max_a + 1):
        for c in range(max_c + 1):
            # Q = sum_{l=0}^a coeff_l * u_0^{a-l} w_1^{c+l+1}
            # coeff_l = - a! c! / ((a-l)! (c+l+1)!)
            q_terms: dict[tuple[int, int], Fraction] = {}
            fa_fc = factorial(a) * factorial(c)
            for l in range(a + 1):
                q_terms[(a - l, c + l + 1)] = -Fraction(
                    fa_fc, factorial(a - l) * factorial(c + l + 1)
                )
            # Apply D_0 = d/du_0 - d/dw_1
            out: dict[tuple[int, int], Fraction] = {}
            for (p0, p1), val in q_terms.items():
                if p0 > 0:
                    key = (p0 - 1, p1)
                    out[key] = out.get(key, Fraction(0)) + val * p0
                if p1 > 0:
                    key = (p0, p1 - 1)
                    out[key] = out.get(key, Fraction(0)) - val * p1
            out = {k_: v_ for k_, v_ in out.items() if v_ != 0}
            assert out == {(a, c): Fraction(1)}, f"Telescoping failed at a={a}, c={c}: {out}"
            checked += 1
    return checked


def verify_ast_zero_float(path: pathlib.Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, float_imports) for a Python source file."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    float_imports = 0
    banned_funcs = {"float", "complex", "sin", "cos", "exp", "log", "sqrt", "pow"}
    banned_mods = {"numpy", "scipy", "mpmath", "cmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_funcs:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in banned_funcs:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                float_imports += 1
    return (float_lits, float_calls, float_imports)


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    ast_counts = verify_ast_zero_float(this_file)
    assert ast_counts == (0, 0, 0), f"AST zero-float audit failed: {ast_counts}"

    # 1. Exact Q direct power-ideal + socle verification (ZERO apolarity assumed!)
    direct_grid = [
        (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4),
        (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4),
        (2, 3, 1), (2, 3, 2), (2, 3, 3),
        (2, 4, 1), (2, 4, 2),
        (3, 1, 1), (3, 1, 2), (3, 1, 3),
        (3, 2, 1), (3, 2, 2), (3, 2, 3),
        (3, 3, 1), (3, 3, 2),
        (4, 1, 1), (4, 1, 2),
        (4, 2, 1), (4, 2, 2),
        (5, 1, 1), (5, 1, 2),
        (5, 2, 1), (5, 2, 2),
    ]
    direct_results = [verify_direct_power_ideal_q(k, n, d) for (k, n, d) in direct_grid]

    # 2. Exact Q apolarity orthogonality verification
    apolar_grid = [(2, 1, 2), (2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 1, 2), (3, 2, 2), (4, 2, 2)]
    for k, n, d in apolar_grid:
        verify_apolarity_orthogonality_q(k, n, d)

    # 3. Exact Q telescoping antiderivative verification (Case C2)
    tele_count = verify_telescoping_antiderivative_q(12, 12)

    # 4. Exact Z combinatorial identity (comp) == (comp2) across wide grid
    id_checked = 0
    for k in range(2, 11):
        for n in range(1, 9):
            for d in range(1, 13):
                for j in range(max(0, d - 1)):
                    lhs = hf_multicyclic_formula(k, n, d, j)
                    rhs = hf_fat_points_formula(k, n, d, j)
                    assert lhs == rhs, f"Identity fail at {(k,n,d,j)}: {lhs} != {rhs}"
                    id_checked += 1
    # High-parameter spot checks
    high_spots = [(12, 10, 20, 5), (15, 8, 25, 10), (4, 2, 8, 4), (2, 2, 3, 0)]
    spot_vals = {}
    for k, n, d, j in high_spots:
        lhs = hf_multicyclic_formula(k, n, d, j)
        rhs = hf_fat_points_formula(k, n, d, j)
        assert lhs == rhs
        spot_vals[f"k={k},n={n},d={d},j={j}"] = lhs

    # Backelin-Oneto explicit benchmarks & typo checks:
    # (a) Worked example k=4, n=2, d=8, i=28 (j=4): HF == 195
    assert hf_multicyclic_formula(4, 2, 8, 4) == 195
    assert hf_fat_points_formula(4, 2, 8, 4) == 195
    # (b) Remark 3.10 typo check at k=2, n=2, d=3, m=2d-3=3 (j=0): true HF = 6 = (n+1)C(n+d-3,n-1), not 9
    assert hf_multicyclic_formula(2, 2, 3, 0) == 6
    assert (2 + 1) * comb(2 + 3 - 3, 2 - 1) == 6
    # (c) Conjecture 3 displayed typo check at k=3, n=2, d=3, j=1 (m=7):
    #     wt(h) = 3 satisfies 3 < (k-1)(d-j) = 4 and has dim R_{7, (1,1,1)} = C(2+2,2)-C(2+1,2) = 6-3 = 3 > 0,
    #     whereas 3 is NOT < d - j = 2!
    r_323 = [r for r in direct_results if (r["k"], r["n"], r["d"]) == (3, 2, 3)][0]
    assert r_323["hf"][7] == 9  # top degree 3*3-2 = 7 has dim C(3,2)*C(3,1) = 9
    assert r_323["socle"][6] == 2  # non-top socle in degree 6 = 3*3-3

    # Build Table 1 & Table 2 certificate entries for check_tex_parity.py
    table1_cases = [
        (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 3, 2), (2, 3, 3), (2, 4, 2),
        (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2),
        (4, 1, 2), (4, 2, 2), (5, 2, 2),
    ]
    res_by_key = {(r["k"], r["n"], r["d"]): r for r in direct_results}
    table1 = [res_by_key[key] for key in table1_cases]

    table2_params = [
        (2, 2, 4), (2, 4, 5), (3, 2, 3), (3, 3, 4), (3, 4, 4),
        (4, 2, 3), (4, 3, 4), (4, 4, 5), (5, 2, 3), (5, 3, 4),
    ]
    table2 = []
    for k, n, d in table2_params:
        tm = t_max_socle(k, n, d)
        soc_list = []
        for t in range(tm, 0, -1):
            m = k * d - 1 - t
            soc_list.append({"deg": m, "dim": socle_dim_formula(k, n, d, m)})
        table2.append({
            "k": k, "n": n, "d": d,
            "D": (k - 1) * d,
            "top_deg": k * d - 2,
            "t_max": tm,
            "level": is_level_formula(k, n, d),
            "gorenstein": is_gorenstein_formula(k, n, d),
            "socle_nonzero": soc_list,
            "total_socle_dim": sum(x["dim"] for x in soc_list),
        })

    cert = {
        "ast_zero_float": list(ast_counts),
        "direct_q_cases_verified": len(direct_results),
        "total_mu_maps_verified": sum(r["mu_maps_checked"] for r in direct_results),
        "apolarity_orthogonality_cases": len(apolar_grid),
        "telescoping_antiderivative_cases": tele_count,
        "combinatorial_identity_pairs_verified": id_checked,
        "high_parameter_spot_checks": spot_vals,
        "table1": table1,
        "table2": table2,
    }
    cert_path = this_file.parent.parent / "certs" / "verification_cert.json"
    cert_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")

    print(f"AST_ZERO_FLOAT = {ast_counts}")
    print(f"DIRECT_Q_CASES = {len(direct_results)} (mu_maps={cert['total_mu_maps_verified']})")
    print(f"APOLARITY_ORTHOGONALITY_CASES = {len(apolar_grid)}")
    print(f"TELESCOPING_CASES = {tele_count}")
    print(f"COMBINATORIAL_IDENTITY_PAIRS = {id_checked}")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
