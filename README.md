# Exact Generalized Pythagorean Rado Numbers on All Squares $k^2$ ($k \ge 8$), Universal Frobenius-13 Lower Bound, and 940 Certified Terms of OEIS `A250026` (`n = 61..1000`)

**2-Color Nonlinear Rado Numbers $R_2(x_1^2 + x_2^2 + \dots + x_n^2 = z^2)$ — Version 3.0.0**

- **Author**: Rodrigue Roland (Haute École de la Province de Liège, Belgium — ORCID [`0009-0007-1319-7083`](https://orcid.org/0009-0007-1319-7083))
- **Zenodo v3.0.0 DOI**: [`10.5281/zenodo.25716510`](https://doi.org/10.5281/zenodo.25716510) (Concept DOI: [`10.5281/zenodo.25699750`](https://doi.org/10.5281/zenodo.25699750); v2.0.0: [`10.5281/zenodo.25705453`](https://doi.org/10.5281/zenodo.25705453); v1.0.0: [`10.5281/zenodo.25699751`](https://doi.org/10.5281/zenodo.25699751))
- **Preprint PDF (v3.0.0)**: [`rado_a250026_extension_v3.pdf`](rado_a250026_extension_v3.pdf)
- **Extended OEIS b-file (`n = 1..1000`)**: [`b250026_extended_1000.txt`](b250026_extended_1000.txt)

## Main Results (Version 3.0.0)

1. **Universal Exact-Square Theorem (`rado_pyth_exact_square` — PROVED in pure Lean 4.36.0)**:
   $$a(k^2) = k^2 + 1 \qquad \forall\, k \ge 8 \quad (\text{both even and odd}).$$
   Combines an elementary 7-branch Frobenius-semigroup + polynomial-identity refutation for **all** $k \ge 14$ with six Lean-kernel-verified RUP refutations for $k \in \{8, 9, 10, 11, 12, 13\}$.
2. **Universal Frobenius-13 Lower Bound (`rado_pyth_frobenius_lower` / `_sqrt_lower` — PROVED in pure Lean 4.36.0)**:
   For **every** integer $n \ge 2$, let $m_0 := \lceil\sqrt{n}\rceil$ and
   $$m(n) := \begin{cases} m_0 + 1 & \text{if } m_0^2 - n \in \{1, 2, 4, 5, 7, 10, 13\} = \mathbb{N} \setminus \langle 3, 8 \rangle, \\ m_0 & \text{otherwise.} \end{cases}$$
   Then $a(n) \ge z_2(n, m(n)) \ge \lceil m(n)\sqrt{n} \rceil + 1$ for all $n \ge 2$. This law explains the $-1/2$ descent slope, the 7 Frobenius-13 spikes (peaking at $E_{\max}(k) = k + 9$ at $n = (k+1)^2 - 13$), and matches $a(n)$ with **zero error on all 951 consecutive integers $n \in [50, 1000]$**.
3. **940 Brand-New Triply Certified Exact Terms (`n = 61..1000`, `a(1000) = 1014`)** — extending OEIS `A250026` more than **16×** beyond the prior record (`n = 60`, `a(60) = 71`).

## Formal Certification

| Layer | Artifact | Status |
| :--- | :--- | :--- |
| **Lean 4.36.0 Universal Theorems** (`0 sorry`, `0 warnings`, `0 Mathlib`, standard axioms only) | [`lean4_1000/RadoA250026UniversalTheorems.lean`](lean4_1000/RadoA250026UniversalTheorems.lean) | Proves `rado_pyth_exact_square` ($\forall k \ge 8$), `rado_pyth_frobenius_lower`, and `rado_pyth_frobenius_sqrt_lower` ($\forall n \ge 2$) in **`10.3s`** (`RC=0`) |
| **Lean 4.36.0 Witness Proofs** (`943/943` terms, `n = 58..1000`) | [`lean4_1000/`](lean4_1000/) (`Core` + `Part1..Part4` + `Extension1000`) | **943/943** maximal witnesses via fixed-point excess-sum bitmask invariant (`S_max <= 1168`, `120.6s`, `RC=0`) |
| **DRAT (`drat-trim`)** | `certificates/` (`58..200`) + release archive (`201..1000`) | **943/943** unconditional `s VERIFIED` (`0` RAT across `21,639,372` core lemmas) |
| **Independent Python Verifier** | [`verify_all_943.py`](verify_all_943.py) | **943/943** exact DP witnesses + **943/943** logs + **800/800** v2 core CNFs (`968,083` core clauses) PASS in `6.6s` |

## Quick Verification

```bash
cd lean4_1000
LEAN_PATH=. lean -o RadoA250026Core.olean RadoA250026Core.lean
# 1. Verify BOTH universal theorems (a(k^2)=k^2+1 for all k>=8 + Frobenius-13 lower bound for all n>=2) in ~10s:
LEAN_PATH=. lean RadoA250026UniversalTheorems.lean
# 2. Verify all 943 maximal witnesses (n = 58..1000):
for i in 1 2 3 4; do LEAN_PATH=. lean -o RadoA250026Part$i.olean RadoA250026Part$i.lean & done; wait
LEAN_PATH=. lean RadoA250026Extension1000.lean
```
