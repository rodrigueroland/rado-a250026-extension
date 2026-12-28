# 940 New Exact Generalized Pythagorean Rado Numbers (OEIS `A250026`, `n = 61..1000`)

**2-Color Nonlinear Rado Numbers $R_2(x_1^2 + x_2^2 + \dots + x_n^2 = z^2)$ — Version 2.0.0**

- **Author**: Rodrigue Roland (Haute École de la Province de Liège, Belgium — ORCID [`0009-0007-1319-7083`](https://orcid.org/0009-0007-1319-7083))
- **Zenodo v2.0.0 DOI**: [`10.5281/zenodo.25705453`](https://doi.org/10.5281/zenodo.25705453) (Concept DOI: [`10.5281/zenodo.25699750`](https://doi.org/10.5281/zenodo.25699750); v1.0.0: [`10.5281/zenodo.25699751`](https://doi.org/10.5281/zenodo.25699751))
- **Preprint PDF (v2.0.0)**: [`rado_a250026_extension_v2.pdf`](rado_a250026_extension_v2.pdf)
- **Extended OEIS b-file (`n = 1..1000`)**: [`b250026_extended_1000.txt`](b250026_extended_1000.txt)

## Highlights (v2.0.0)

1. **940 Brand-New Exact Certified Terms (`n = 61..1000`, `a(1000) = 1014`)** — extending OEIS `A250026` more than **16×** beyond the prior record (`n = 60`, `a(60) = 71`).
2. **Universal Lower Bound & Identities** (formally proved in pure Lean 4.36.0, zero Mathlib, zero `sorry`):
   - `rado_pyth_ge_n_plus_1`: $a(n) \ge n + 1$ for **all** $n \ge 2$.
   - `square_two_distinct_identity`: $(4a^2)a^2 + (k^2 - 4a^2)k^2 = (k^2 - 2a^2)^2$ for all $k \ge 2a$.
   - `near_square_k2_minus_3_identity`: $(k^2 - 4)\cdot 1^2 + 1\cdot 2^2 = k^2$ for all $k \ge 2$.
3. **Exact Classification of Minimal Excess $E(n) = a(n) - n$ on `[61, 1000]`**:
   - **$E(n) = 1 \iff n = k^2$** on **all 24 consecutive squares** $8 \le k \le 31$ (`64..961`, 12 even + 12 odd), each with a microscopic DRAT core of only `8..19` lemmas!
   - **$E(n) = 2$ never occurs** on `[61, 1000]` (last occurrences: `a(25) = 27`, `a(49) = 51`).
   - **$E(n) \in \{3, 4\} \iff n = k^2 - 3$** on **all 24 consecutive near-squares** $8 \le k \le 31$ (`11` with $E = 3$, `13` with $E = 4$); every other $n \in [61, 1000]$ has $E(n) \ge 5$.
4. **Modulo-3 Obstruction & 3-Distinct Seeding**: When $n \equiv 2 \pmod 3$, $(n-m)\cdot 1^2 + m\cdot 2^2 \equiv 2 \pmod 3$ can never be a square, eliminating all `{1, 2, z}` 2-distinct clauses. Seeding compact 3-distinct clauses (`u3 <= 12`) yielded a `>100,000×` speedup on the hardest instance `n = 887` (`a(887) = 925`, `E = +38`, `CaDiCaL 0.08s`, `drat-trim 0.148s`, `65` core lemmas).

## Triple Formal Certification (`n = 58..1000`, 943 Terms)

| Layer | Artifact | Status |
| :--- | :--- | :--- |
| **Lean 4.36.0** (0 `sorry`, 0 `native_decide`, 0 Mathlib, standard axioms only) | [`lean4_1000/`](lean4_1000/) (`Core` + `Part1..Part4` + `Extension1000`) | 3 universal theorems + **943/943** maximal witnesses (`n = 58..1000`) via fixed-point excess-sum bitmask invariant (`S_max <= 1168`, `exit 0`, `120.6s` parallel) |
| **DRAT (`drat-trim`)** | `certificates/` (`58..200`) + `zenodo_rado_a250026_v2_artifact.zip` (`201..1000`) | **943/943** unconditional `s VERIFIED` (`0` RAT lemmas across `21,639,372` core lemmas) |
| **Independent Python Verifier** | [`verify_all_943.py`](verify_all_943.py) | **943/943** exact DP witnesses (`0.06s`) + **943/943** `drat-trim` logs (`0.16s`) + all **800/800** v2 core CNFs (`968,083` core clauses, `720,238` unique equations, `5.96s`) PASS |

## Quick Verification

```bash
# 1. Pure Lean 4.36.0 kernel verification of all 943 terms (n = 58..1000, exit 0, 0 sorry)
cd lean4_1000
LEAN_PATH=. lean -o RadoA250026Core.olean RadoA250026Core.lean
for i in 1 2 3 4; do LEAN_PATH=. lean -o RadoA250026Part$i.olean RadoA250026Part$i.lean & done; wait
LEAN_PATH=. lean RadoA250026Extension1000.lean

# 2. Zero-dependency Python verification (with certificates_1000 extracted from release archive)
python verify_all_943.py
```
