# 140 New Exact Generalized Pythagorean Rado Numbers (OEIS `A250026`, `n = 61..200`)

**2-Color Nonlinear Rado Numbers $R_2(x_1^2 + x_2^2 + \dots + x_n^2 = z^2)$**

- **Author**: Rodrigue Roland (Haute École de la Province de Liège, Belgium — ORCID [`0009-0007-1319-7083`](https://orcid.org/0009-0007-1319-7083))
- **Preprint PDF**: [`rado_a250026_extension.pdf`](rado_a250026_extension.pdf)
- **Extended OEIS b-file (`n = 1..200`)**: [`b250026_extended_200.txt`](b250026_extended_200.txt)

## Highlights

1. **140 Brand-New Exact Certified Terms (`n = 61..200`)** — more than tripling the previously known OEIS `A250026` range (`n = 1..60`, ending at `a(60) = 71`).
2. **Universal Lower Bound Theorem** (`rado_pyth_ge_n_plus_1`, formally proved in pure Lean 4.36.0 for **all** $n \ge 2$):
   $$a(n) \ge n + 1 \qquad \forall\, n \ge 2.$$
3. **Exactness on Every Perfect Square $k \ge 8$ (Including Odd Squares!)**:
   Every square $n = k^2$ for $k \in \{8, 9, 10, 11, 12, 13, 14\}$ achieves exact equality $a(k^2) = k^2 + 1$ ($a(64)=65$, $a(81)=82$, $a(100)=101$, $a(121)=122$, $a(144)=145$, $a(169)=170$, $a(196)=197$), with $a(81) = 82$ being the first odd square to attain the universal lower bound.

## Triple Formal Certification

| Layer | Artifact | Status |
| :--- | :--- | :--- |
| **Lean 4.36.0** (0 `sorry`, 0 `native_decide`, 0 Mathlib, standard axioms only) | [`RadoA250026Extension.lean`](RadoA250026Extension.lean) | Universal theorem `rado_pyth_ge_n_plus_1` + **143/143** maximal witnesses (`n = 58..200`) via fixed-point excess-sum bitmask invariant (`exit 0`, ~13s) |
| **DRAT (`drat-trim`)** | [`certificates/`](certificates/) | **143/143** unconditional `s VERIFIED` (`0` RAT lemmas, `40,301` core lemmas, `595,629` resolution steps, backed by `138,178` verified arithmetic identities) |
| **Independent Python Verifier** | [`verify_all_143.py`](verify_all_143.py) | **143/143** exact DP witnesses + `138,178` equations + **143/143** byte-exact CNFs + **143/143** `drat-trim` logs PASS |

## Quick Verification

```bash
# 1. Zero-dependency Python verification (~1 second)
python verify_all_143.py

# 2. Pure Lean 4.36.0 kernel verification (~13 seconds, exit 0, 0 sorry)
lean RadoA250026Extension.lean
```
