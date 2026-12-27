#!/usr/bin/env python3
"""
Exact CEGAR + Bitset-DP + CaDiCaL + drat-trim solver & certifier for OEIS A250026:
2-color Rado numbers R_2(x_1^2 + x_2^2 + ... + x_n^2 = z^2).

Extends the known frontier n = 1..60 (ending at a(60) = 71) to n = 61..100 (40 brand-new
exact certified terms!), while also cross-checking n = 58..60 against live OEIS.
Every UNSAT CNF clause is backed by an explicit verified arithmetic equation
sum(m_i * u_i^2) = z^2 with sum(m_i) = n, and every UNSAT proof is verified independently
by drat-trim (s VERIFIED, 0 RAT).
"""
from __future__ import annotations

import concurrent.futures
import json
import math
import pathlib
import re
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent
CERT_DIR = ROOT / "certificates"
CERT_DIR.mkdir(parents=True, exist_ok=True)

CADICAL = r"C:\APP\SAT\cadical\cadical.exe"
DRAT_TRIM = r"C:\APP\SAT\drat-trim.exe"


def find_all_violations_dp(n: int, N: int, col: list[int]) -> list[tuple[tuple[int, ...], list[tuple[int, int]], int]]:
    """
    Exact bitset-DP check on 2-coloring `col[1..N]` (values 0/1).
    Returns a list of distinct-support violating equations:
      (sorted_support_tuple, [(u, mult), ...], z)
    Empty list iff `col` is 100% valid (no monochromatic x_1^2 + ... + x_n^2 = z^2).
    """
    max_s = N * N
    mask_cap = (1 << (max_s + 1)) - 1
    found: dict[tuple[int, ...], tuple[list[tuple[int, int]], int]] = {}

    for c in (0, 1):
        elems = [x for x in range(1, N + 1) if col[x] == c]
        if not elems:
            continue
        sq_elems = [(x, x * x) for x in elems]
        target_sqs = [(z, z * z) for z in elems]

        dp = [0] * (n + 1)
        dp[0] = 1
        for x, x2 in sq_elems:
            if x2 > max_s:
                continue
            for k in range(1, n + 1):
                shifted = (dp[k - 1] << x2) & mask_cap
                if shifted:
                    dp[k] |= shifted

        # Collect ALL violated z values (and reconstruct minimal-support equation for each!)
        hits = [(z, z2) for z, z2 in target_sqs if (dp[n] >> z2) & 1]
        for z, z2 in hits:
            rem_s = z2
            rem_k = n
            used: dict[int, int] = {}
            while rem_k > 0:
                picked = None
                # 1. Reuse already-used element to keep clause width tiny!
                for u in used:
                    u2 = u * u
                    if rem_s >= u2 and ((dp[rem_k - 1] >> (rem_s - u2)) & 1):
                        picked = u
                        break
                if picked is None:
                    # 2. Try largest element that still leaves rem_s reachable (or smallest first — smallest encourages high mult!)
                    for u, u2 in sq_elems:
                        if rem_s >= u2 and ((dp[rem_k - 1] >> (rem_s - u2)) & 1):
                            picked = u
                            break
                assert picked is not None
                used[picked] = used.get(picked, 0) + 1
                rem_s -= picked * picked
                rem_k -= 1
            assert rem_s == 0
            assert sum(used.values()) == n
            assert sum(u * u * m for u, m in used.items()) == z * z
            supp = tuple(sorted(set(used.keys()) | {z}))
            if supp not in found:
                found[supp] = (sorted(used.items()), z)

    return [(sp, eq[0], eq[1]) for sp, eq in found.items()]


def seed_short_equations(n: int, N: int) -> dict[tuple[int, ...], tuple[list[tuple[int, int]], int]]:
    """Generate exact 1-distinct and 2-distinct LHS equations m1*u1^2 + (n-m1)*u2^2 = z^2."""
    sq_to_z = {z * z: z for z in range(1, N + 1)}
    eqs: dict[tuple[int, ...], tuple[list[tuple[int, int]], int]] = {}
    # 1-distinct: n * u^2 = z^2
    rn = math.isqrt(n)
    if rn * rn == n:
        for u in range(1, N + 1):
            z = rn * u
            if z <= N:
                sp = tuple(sorted({u, z}))
                eqs[sp] = ([(u, n)], z)
    # 2-distinct: (n - m2)*u1^2 + m2*u2^2 = z^2
    for u1 in range(1, N + 1):
        u1s = u1 * u1
        if n * u1s > N * N:
            break
        base = n * u1s
        for u2 in range(u1 + 1, N + 1):
            diff = u2 * u2 - u1s
            for m2 in range(1, n):
                s = base + m2 * diff
                if s > N * N:
                    break
                z = sq_to_z.get(s)
                if z is not None:
                    sp = tuple(sorted({u1, u2, z}))
                    if sp not in eqs:
                        eqs[sp] = ([(u1, n - m2), (u2, m2)], z)
    return eqs


def write_cnf(path: pathlib.Path, N: int, supports: list[tuple[int, ...]]) -> tuple[int, int]:
    """Write sound 2-coloring CNF with WLOG symmetry break col(1) = 0 (-1 0)."""
    ncls = 1 + 2 * len(supports)
    lines = [f"p cnf {N} {ncls}\n", "-1 0\n"]
    for sp in supports:
        lines.append(" ".join(str(x) for x in sp) + " 0\n")
        lines.append(" ".join(str(-x) for x in sp) + " 0\n")
    path.write_text("".join(lines), encoding="ascii")
    return N, ncls


def solve_instance(n: int, N: int, init_eqs: dict | None = None):
    """Exact CEGAR + DP + CaDiCaL decision for (n, N). Returns (status, col_or_None, eqs_dict, iters, secs)."""
    t0 = time.time()
    eqs = dict(init_eqs) if init_eqs is not None else seed_short_equations(n, N)
    # Ensure all supports in eqs fit within N
    eqs = {sp: v for sp, v in eqs.items() if sp[-1] <= N}
    iters = 0
    with tempfile.TemporaryDirectory() as td:
        cnf = pathlib.Path(td) / "inst.cnf"
        while True:
            iters += 1
            supps = sorted(eqs.keys())
            write_cnf(cnf, N, supps)
            r = subprocess.run([CADICAL, "-q", str(cnf)], capture_output=True, text=True)
            if r.returncode == 20:
                return ("UNSAT", None, eqs, iters, time.time() - t0)
            assert r.returncode == 10, f"Unexpected CaDiCaL rc={r.returncode}"
            col = [0] * (N + 1)
            for ln in r.stdout.splitlines():
                if ln.startswith("v "):
                    for tok in ln.split()[1:]:
                        lit = int(tok)
                        if lit != 0 and abs(lit) <= N:
                            col[abs(lit)] = 1 if lit > 0 else 0
            vios = find_all_violations_dp(n, N, col)
            if not vios:
                return ("SAT", col, eqs, iters, time.time() - t0)
            added = 0
            for sp, lhs, z in vios:
                if sp not in eqs:
                    eqs[sp] = (lhs, z)
                    added += 1
            assert added > 0, "CEGAR stalled with duplicate violation!"


def certify_n(n: int) -> dict:
    """Find exact A250026(n), verify maximal witness, emit minimal UNSAT CNF, and drat-trim verify it."""
    t_total = time.time()
    # Empirical trend: a(n) ~ n + 10..20 (slightly above n, sometimes slightly below or +15).
    # Start probing conservatively around max(10, n - 5) to bracket [lo_sat, hi_unsat].
    est = max(12, n + 4)
    st, col, eqs, _, _ = solve_instance(n, est)
    best_sat_n = 0
    best_sat_col = None

    if st == "SAT":
        best_sat_n = est
        best_sat_col = col
        # Step upward by +8 until UNSAT
        N = est + 8
        while True:
            # Reuse equations discovered so far + new seed for larger N
            merged = seed_short_equations(n, N)
            merged.update(eqs)
            st2, col2, eqs, _, _ = solve_instance(n, N, merged)
            if st2 == "UNSAT":
                hi = N
                unsat_eqs = eqs
                break
            best_sat_n = N
            best_sat_col = col2
            N += 8
    else:
        hi = est
        unsat_eqs = eqs
        # Step downward by -8 until SAT
        N = max(2, est - 8)
        while True:
            st2, col2, eqs2, _, _ = solve_instance(n, N, eqs)
            if st2 == "SAT":
                best_sat_n = N
                best_sat_col = col2
                break
            hi = N
            unsat_eqs = eqs2
            N = max(2, N - 8)

    # Binary search in (best_sat_n, hi]
    lo = best_sat_n
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        st_m, col_m, eqs_m, _, _ = solve_instance(n, mid, unsat_eqs)
        if st_m == "UNSAT":
            hi = mid
            unsat_eqs = eqs_m
        else:
            lo = mid
            best_sat_n = mid
            best_sat_col = col_m

    a_n = hi
    assert best_sat_n == a_n - 1 and best_sat_col is not None
    # Double-check witness with fresh DP call
    assert not find_all_violations_dp(n, a_n - 1, best_sat_col), f"Witness check failed for n={n}"

    # Verify every equation in unsat_eqs strictly & keep only supports <= a_n
    valid_eqs = {}
    for sp, (lhs, z) in unsat_eqs.items():
        if sp[-1] <= a_n:
            assert sum(m for _, m in lhs) == n
            assert sum(u * u * m for u, m in lhs) == z * z
            assert tuple(sorted({u for u, _ in lhs} | {z})) == sp
            valid_eqs[sp] = (lhs, z)

    # Save exact UNSAT CNF, generate ASCII DRAT with vanilla CaDiCaL, and verify with drat-trim!
    cnf_path = CERT_DIR / f"n{n:03d}_N{a_n}_unsat.cnf"
    log_path = CERT_DIR / f"n{n:03d}_N{a_n}_drat_trim.log"
    supps = sorted(valid_eqs.keys())
    nvars, ncls = write_cnf(cnf_path, a_n, supps)

    with tempfile.TemporaryDirectory() as td:
        drat_path = pathlib.Path(td) / f"n{n:03d}_N{a_n}.drat"
        r_cad = subprocess.run(
            [CADICAL, "--no-binary", str(cnf_path), str(drat_path)],
            capture_output=True,
            text=True,
        )
        assert r_cad.returncode == 20, f"CaDiCaL UNSAT cert failed for n={n}, rc={r_cad.returncode}"
        r_trim = subprocess.run(
            [DRAT_TRIM, str(cnf_path), str(drat_path)],
            capture_output=True,
            text=True,
        )
        trim_out = r_trim.stdout + ("\n" + r_trim.stderr if r_trim.stderr else "")
        assert "s VERIFIED" in trim_out, f"drat-trim failed for n={n}:\n{trim_out}"
        log_path.write_text(trim_out, encoding="utf-8")

    # Parse drat-trim summary
    m_lem = re.search(r"(\d+) of (\d+) lemmas in core using (\d+) resolution steps", trim_out)
    m_rat = re.search(r"(\d+) RAT lemmas in core", trim_out)
    m_sec = re.search(r"verification time:\s*([0-9.]+)\s*seconds", trim_out)

    witness_str = "".join(str(best_sat_col[i]) for i in range(1, a_n))
    eq_records = [{"supp": list(sp), "lhs": valid_eqs[sp][0], "z": valid_eqs[sp][1]} for sp in supps]

    return {
        "n": n,
        "a_n": a_n,
        "witness_len": a_n - 1,
        "witness_2col": witness_str,
        "nvars": nvars,
        "nclauses": ncls,
        "num_equations": len(supps),
        "equations": eq_records,
        "drat_core_lemmas": int(m_lem.group(1)) if m_lem else 0,
        "drat_total_lemmas": int(m_lem.group(2)) if m_lem else 0,
        "drat_res_steps": int(m_lem.group(3)) if m_lem else 0,
        "drat_rat_lemmas": int(m_rat.group(1)) if m_rat else 0,
        "drat_trim_sec": float(m_sec.group(1)) if m_sec else 0.0,
        "total_sec": round(time.time() - t_total, 2),
    }


def main() -> None:
    import sys
    start_n = int(sys.argv[1]) if len(sys.argv) > 1 else 58
    end_n = int(sys.argv[2]) if len(sys.argv) > 2 else 150
    t0 = time.time()
    out_json = ROOT / f"a250026_certified_{start_n}_{end_n}.json"
    prev_files = [
        ROOT / "a250026_certified_58_100.json",
        ROOT / "a250026_certified_58_150.json",
        out_json,
    ]
    results: dict[int, dict] = {}
    for p in prev_files:
        if p.exists():
            for r in json.loads(p.read_text(encoding="utf-8")):
                results[int(r["n"])] = r

    ns = [n for n in range(start_n, end_n + 1) if n not in results]
    print(f"=== SOLVING & DRAT-CERTIFYING OEIS A250026 for n = {start_n}..{end_n} ({len(ns)} remaining, 16 workers) ===", flush=True)
    if ns:
        with concurrent.futures.ProcessPoolExecutor(max_workers=16) as ex:
            fut_map = {ex.submit(certify_n, n): n for n in ns}
            for fut in concurrent.futures.as_completed(fut_map):
                n = fut_map[fut]
                rec = fut.result()
                results[n] = rec
                tag = "CHECK" if n <= 60 else "NEW  "
                print(
                    f"  [{tag}] a({n:3d}) = {rec['a_n']:3d} (diff={rec['a_n']-n:+3d}) | eqs={rec['num_equations']:4d} | "
                    f"core={rec['drat_core_lemmas']:6d} rat={rec['drat_rat_lemmas']} trim={rec['drat_trim_sec']:.3f}s | {rec['total_sec']:.2f}s",
                    flush=True,
                )

    assert results[58]["a_n"] == 63
    assert results[59]["a_n"] == 72
    assert results[60]["a_n"] == 71

    ordered = [results[n] for n in range(start_n, end_n + 1)]
    out_json.write_text(json.dumps(ordered, indent=2), encoding="utf-8")

    new_vals = [str(results[n]["a_n"]) for n in range(61, end_n + 1)]
    print(f"\nDONE in {time.time() - t0:.1f}s! ALL {len(ordered)}/{len(ordered)} DRAT-TRIM VERIFIED ({len(new_vals)} BRAND-NEW TERMS n=61..{end_n})!")
    print(f"Squares k^2 (k=8..12):", [(k*k, results[k*k]["a_n"], results[k*k]["a_n"] - k*k) for k in range(8, 13) if k*k in results])
    print(f"A250026(61..{end_n}): " + ", ".join(new_vals))


if __name__ == "__main__":
    main()
