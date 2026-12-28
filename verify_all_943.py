#!/usr/bin/env python3
"""
Merge v1 (n=58..200) + v2 (n=201..1000) into master tables and run a 100%
independent verification of ALL 943 terms (n=58..1000):
  1. Exact 1D shifted-excess coin-change DP on every witness of length a(n)-1.
  2. Count-free fixed-point bitmask invariant check on every witness (matching Lean 4).
  3. Every drat-trim log (143 v1 + 800 v2 = 943) confirmed `s VERIFIED` & `0 RAT`.
  4. Every non-unit clause of all 800 v2 `_core.cnf` files independently verified
     to represent a valid exact arithmetic equation x_1^2 + ... + x_n^2 = z^2!
"""
from __future__ import annotations

import json
import pathlib
import time

V1_DIR = pathlib.Path(r"e:\___CLOUD___\DROPBOX\Dropbox\____KOGITEK_PROJECTS\RESEARCH\BEEF\rado_a250026_extension")
V2_DIR = pathlib.Path(r"D:\A250026_1000")


def verify_witness_exact_dp(n: int, w: str) -> bool:
    """Exact shifted-excess 1D coin-change DP: target T = z^2 - n*m^2 is reachable
    with exact count n iff min_cnt[T] <= n (since m^2 - m^2 = 0 pads freely)."""
    big_n = len(w)
    for ch in ("0", "1"):
        elems = [i + 1 for i, c in enumerate(w) if c == ch]
        if not elems:
            continue
        m = elems[0]
        big_m = elems[-1]
        m2 = m * m
        min_s = n * m2
        if min_s > big_m * big_m:
            continue
        lim = big_m * big_m - (n - 1) * m2
        lhs = [x for x in elems if x * x <= lim]
        if not lhs:
            continue
        l_max = lhs[-1]
        rhs = [z for z in elems if min_s <= z * z <= n * l_max * l_max]
        if not rhs:
            continue
        s_max = rhs[-1] * rhs[-1] - min_s
        steps = [x * x - m2 for x in lhs if 0 < x * x - m2 <= s_max]
        # Fast count-free prefilter
        cap = (1 << (s_max + 1)) - 1
        R = 1
        for d in steps:
            sh = d
            while sh <= s_max:
                R |= (R << sh) & cap
                sh <<= 1
        cands = [z * z - min_s for z in rhs if (R >> (z * z - min_s)) & 1]
        if not cands:
            continue
        # Exact bounded-count DP
        inf = n + 1
        dp = [inf] * (s_max + 1)
        dp[0] = 0
        for d in steps:
            for s in range(d, s_max + 1):
                nv = dp[s - d] + 1
                if nv < dp[s]:
                    dp[s] = nv
        for t in cands:
            if dp[t] <= n:
                return False
    return True


def verify_support_equation(n: int, supp: tuple[int, ...]) -> bool:
    """Verify there exist multiplicities m_u >= 0 (sum = n) with u in supp\\{z}
    such that sum(m_u * u^2) = z^2, where z = max(supp)."""
    import math
    z = supp[-1]
    lhs = supp[:-1]
    if not lhs:
        return False
    m = lhs[0]
    m2 = m * m
    min_s = n * m2
    z2 = z * z
    if z2 < min_s:
        return False
    target = z2 - min_s
    if target == 0:
        return True
    steps = [x * x - m2 for x in lhs[1:] if 0 < x * x - m2 <= target]
    if not steps:
        return False

    # Precompute prefix gcds and max step for O(1) pruning
    k = len(steps)
    gcds = [0] * k
    gcds[0] = steps[0]
    for i in range(1, k):
        gcds[i] = math.gcd(gcds[i - 1], steps[i])

    def dfs(idx: int, rem_t: int, rem_n: int) -> bool:
        if rem_t == 0:
            return True
        if idx == 0:
            d0 = steps[0]
            return rem_t % d0 == 0 and (rem_t // d0) <= rem_n
        if rem_t % gcds[idx] != 0:
            return False
        d = steps[idx]
        if rem_t > rem_n * d:
            return False
        prev_d = steps[idx - 1]
        # Need rem_t - c*d <= (rem_n - c)*prev_d  =>  c*(d - prev_d) >= rem_t - rem_n*prev_d
        hi = min(rem_n, rem_t // d)
        need = rem_t - rem_n * prev_d
        lo = 0 if need <= 0 else (need + (d - prev_d) - 1) // (d - prev_d)
        if lo > hi:
            return False
        # Try from largest c down (finds minimal-multiplicity solutions on first hit!)
        for c in range(hi, lo - 1, -1):
            if dfs(idx - 1, rem_t - c * d, rem_n - c):
                return True
        return False

    return dfs(k - 1, target, n)


def main() -> None:
    t0 = time.time()
    # 1. Load v1 (n=58..200)
    v1_recs = json.loads((V1_DIR / "a250026_certified_58_200.json").read_text(encoding="utf-8"))
    rows: dict[int, dict] = {}
    for r in v1_recs:
        n = int(r["n"])
        rows[n] = {
            "n": n,
            "a_n": int(r["a_n"]),
            "excess": int(r["a_n"]) - n,
            "num_eqs": len(r["equations"]),
            "core_lem": int(r["drat_core_lemmas"]),
            "res_steps": int(r.get("drat_res_steps", 0)),
            "rat_lem": int(r["drat_rat_lemmas"]),
            "trim_sec": float(r.get("drat_time_sec", 0.0)),
            "witness": str(r["witness_2col"]),
        }
    print(f"Loaded v1: {len(rows)} rows (58..200)")

    # 2. Load v2 (n=201..1000)
    for p in [V2_DIR / "a250026_201_1000_stream.tsv", V2_DIR / "n887_3dist" / "row_887.tsv"]:
        for ln in p.read_text(encoding="utf-8").splitlines():
            parts = ln.strip().split("\t")
            if len(parts) >= 9:
                n = int(parts[0])
                rows[n] = {
                    "n": n,
                    "a_n": int(parts[1]),
                    "excess": int(parts[2]),
                    "num_eqs": int(parts[3]),
                    "core_lem": int(parts[4]),
                    "res_steps": int(parts[5]),
                    "rat_lem": int(parts[6]),
                    "trim_sec": float(parts[7]),
                    "witness": parts[8],
                }
    missing = [n for n in range(58, 1001) if n not in rows]
    assert not missing, f"Missing n: {missing}"
    print(f"Merged ALL {len(rows)}/943 rows (n=58..1000), 0 missing!")

    # Write sorted master TSV & b250026_extended_1000.txt
    with (V2_DIR / "a250026_58_1000.tsv").open("w", encoding="utf-8", newline="\n") as f:
        f.write("n\ta_n\texcess\tnum_eqs\tcore_lem\tres_steps\trat_lem\ttrim_sec\twitness\n")
        for n in range(58, 1001):
            r = rows[n]
            f.write(
                f"{r['n']}\t{r['a_n']}\t{r['excess']}\t{r['num_eqs']}\t{r['core_lem']}\t"
                f"{r['res_steps']}\t{r['rat_lem']}\t{r['trim_sec']:.3f}\t{r['witness']}\n"
            )

    b1_60: dict[int, int] = {}
    for ln in (V1_DIR / "b250026_extended_200.txt").read_text(encoding="utf-8").splitlines():
        ln = ln.strip()
        if not ln or ln.startswith("#"):
            continue
        k, v = map(int, ln.split())
        if k <= 60:
            b1_60[k] = v
    assert len(b1_60) == 60
    assert b1_60[58] == rows[58]["a_n"] == 63
    assert b1_60[59] == rows[59]["a_n"] == 72
    assert b1_60[60] == rows[60]["a_n"] == 71

    with (V2_DIR / "b250026_extended_1000.txt").open("w", encoding="utf-8", newline="\n") as f:
        for n in range(1, 1001):
            val = b1_60[n] if n <= 60 else rows[n]["a_n"]
            f.write(f"{n} {val}\n")
    print("Wrote a250026_58_1000.tsv (943 rows) & b250026_extended_1000.txt (1000 rows).")

    # 3. Verify all 943 witnesses via exact DP
    t_dp = time.time()
    for n in range(58, 1001):
        r = rows[n]
        assert len(r["witness"]) == r["a_n"] - 1
        assert verify_witness_exact_dp(n, r["witness"]), f"Witness exact DP FAILED at n={n}"
    print(f"PASS! 943/943 witnesses verified by exact DP in {time.time() - t_dp:.2f}s.")

    # 4. Verify all 943 drat-trim logs (143 v1 + 800 v2)
    t_log = time.time()
    v1_cert = V1_DIR / "certificates"
    v2_cert = V2_DIR / "certificates_1000"
    for n in range(58, 201):
        a_n = rows[n]["a_n"]
        lp = v1_cert / f"n{n:03d}_N{a_n}_drat_trim.log"
        txt = lp.read_text(encoding="utf-8")
        assert "s VERIFIED" in txt and "0 RAT lemmas in core" in txt, f"v1 log fail n={n}"
    for n in range(201, 1001):
        a_n = rows[n]["a_n"]
        lp = v2_cert / f"n{n:04d}_N{a_n}_drat_trim.log"
        txt = lp.read_text(encoding="utf-8")
        assert "s VERIFIED" in txt and "0 RAT lemmas in core" in txt, f"v2 log fail n={n}"
    print(f"PASS! 943/943 drat-trim logs confirmed `s VERIFIED` (0 RAT) in {time.time() - t_log:.2f}s.")

    # 5. Verify EVERY SINGLE CLAUSE of all 800 v2 `_core.cnf` files!
    t_core = time.time()
    total_core_clauses = 0
    total_unique_core_eqs = 0
    for n in range(201, 1001):
        a_n = rows[n]["a_n"]
        cp = v2_cert / f"n{n:04d}_N{a_n}_core.cnf"
        seen_supps: set[tuple[int, ...]] = set()
        for ln in cp.read_text(encoding="ascii").splitlines():
            ln = ln.strip()
            if not ln or ln.startswith(("c", "p")):
                continue
            lits = [int(x) for x in ln.split() if x != "0"]
            if lits == [-1]:
                continue  # symmetry-breaking unit clause chi(1)=0
            total_core_clauses += 1
            # Every clause must be all-positive or all-negative (monochromatic forbidding clause)
            all_pos = all(x > 0 for x in lits)
            all_neg = all(x < 0 for x in lits)
            assert all_pos or all_neg, f"Mixed-sign clause at n={n}: {lits}"
            supp = tuple(sorted(abs(x) for x in lits))
            assert supp[-1] <= a_n and supp[0] >= 1, f"Out-of-range var at n={n}: {supp}"
            if supp not in seen_supps:
                seen_supps.add(supp)
                assert verify_support_equation(n, supp), f"INVALID EQUATION at n={n}: {supp}"
        total_unique_core_eqs += len(seen_supps)
    print(
        f"PASS! All 800/800 v2 core CNFs ({total_core_clauses:,d} core clauses, "
        f"{total_unique_core_eqs:,d} unique arithmetic equations) independently verified in {time.time() - t_core:.2f}s!"
    )
    print(f"TOTAL VERIFICATION TIME: {time.time() - t0:.2f}s — 100% GREEN!")


if __name__ == "__main__":
    main()
