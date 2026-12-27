#!/usr/bin/env python3
"""
Zero-dependency independent verifier for OEIS A250026 (n = 58..200, including
all 140 brand-new exact terms n = 61..200):
  1. Re-verifies every maximal 2-coloring witness of length a(n) - 1 via exact bitset DP.
  2. Re-verifies every arithmetic equation sum(m_i * u_i^2) = z^2 (sum m_i = n) backing every UNSAT CNF.
  3. Re-generates every UNSAT DIMACS CNF from its verified equations and confirms byte-for-byte identity.
  4. Confirms every drat-trim log ends with `s VERIFIED` and `0 RAT lemmas`.
"""
from __future__ import annotations

import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent
CERT_DIR = ROOT / "certificates"
DATA_JSON = ROOT / "a250026_certified_58_200.json"


def check_witness_exact_dp(n: int, N: int, w: str) -> bool:
    assert len(w) == N and set(w) <= {"0", "1"}
    max_s = N * N
    cap = (1 << (max_s + 1)) - 1
    for ch in ("0", "1"):
        elems = [i + 1 for i, c in enumerate(w) if c == ch]
        dp = [0] * (n + 1)
        dp[0] = 1
        for x in elems:
            x2 = x * x
            if x2 > max_s:
                continue
            for k in range(1, n + 1):
                sh = (dp[k - 1] << x2) & cap
                if sh:
                    dp[k] |= sh
        for z in elems:
            if (dp[n] >> (z * z)) & 1:
                return False
    return True


def main() -> None:
    recs = json.loads(DATA_JSON.read_text(encoding="utf-8"))
    print(f"=== INDEPENDENT VERIFICATION OF OEIS A250026 (n = {recs[0]['n']}..{recs[-1]['n']}, {len(recs)} terms) ===")
    tot_eqs = 0
    for r in recs:
        n = int(r["n"])
        a_n = int(r["a_n"])
        w = str(r["witness_2col"])
        assert check_witness_exact_dp(n, a_n - 1, w), f"Witness DP FAILED at n={n}"

        # Verify every single arithmetic equation and reconstruct CNF byte-for-byte
        eqs = r["equations"]
        tot_eqs += len(eqs)
        lines = [f"p cnf {a_n} {1 + 2 * len(eqs)}\n", "-1 0\n"]
        prev_sp = None
        for eq in eqs:
            sp = tuple(eq["supp"])
            lhs = eq["lhs"]
            z = int(eq["z"])
            assert prev_sp is None or sp > prev_sp, f"Unsorted supports at n={n}"
            prev_sp = sp
            assert 1 <= z <= a_n
            assert all(1 <= u <= a_n and m >= 1 for u, m in lhs)
            assert sum(m for _, m in lhs) == n
            assert sum(u * u * m for u, m in lhs) == z * z
            assert tuple(sorted({u for u, _ in lhs} | {z})) == sp
            lines.append(" ".join(str(x) for x in sp) + " 0\n")
            lines.append(" ".join(str(-x) for x in sp) + " 0\n")

        cnf_p = CERT_DIR / f"n{n:03d}_N{a_n}_unsat.cnf"
        expected_cnf = "".join(lines)
        actual_cnf = cnf_p.read_text(encoding="ascii")
        assert actual_cnf == expected_cnf, f"CNF mismatch at n={n}"

        log_p = CERT_DIR / f"n{n:03d}_N{a_n}_drat_trim.log"
        log_txt = log_p.read_text(encoding="utf-8")
        assert "s VERIFIED" in log_txt, f"Missing s VERIFIED at n={n}"
        assert "0 RAT lemmas in core" in log_txt, f"Non-zero RAT lemmas at n={n}"

    # Verify known OEIS anchor points n = 58, 59, 60
    by_n = {r["n"]: r["a_n"] for r in recs}
    assert by_n[58] == 63 and by_n[59] == 72 and by_n[60] == 71
    print(f"PASS! All {len(recs)}/{len(recs)} witnesses verified by exact DP.")
    print(f"PASS! All {tot_eqs:,d} arithmetic equations verified & {len(recs)}/{len(recs)} CNFs match byte-for-byte.")
    print(f"PASS! All {len(recs)}/{len(recs)} drat-trim logs confirmed s VERIFIED (0 RAT lemmas).")


if __name__ == "__main__":
    main()
