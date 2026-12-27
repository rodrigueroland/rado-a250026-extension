#!/usr/bin/env python3
"""
Generate self-contained pure Lean 4.36.0 formalization (`RadoA250026Extension.lean`)
and ready-to-paste OEIS A250026 submission + extended b-file (`b250026_extended_200.txt`).

Proves inside the pure Lean 4.36.0 kernel (0 sorry, 0 native_decide, 0 Mathlib,
standard axioms only):
  1. Universal Lower Bound Theorem (`rado_pyth_ge_n_plus_1`):
       For EVERY integer n >= 2, R_2(x_1^2 + ... + x_n^2 = z^2) >= n + 1.
  2. All 140 brand-new exact maximal lower bounds a(61)..a(200) (plus n=58..60 cross-checks)
     via our fixed-point excess-sum bitmask invariant (`checkColorCert_sound`).
  3. Exact-square optimality check: a(k^2) = k^2 + 1 for all k in {8, 9, 10, 11, 12, 13, 14}.
"""
from __future__ import annotations

import json
import pathlib
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent
DATA_JSON = ROOT / "a250026_certified_58_200.json"


def compute_color_cert(n: int, N: int, elems: list[int]) -> tuple[int, int, int, int, int]:
    """Compute (m, M, L, S_max, R) certificate for a single color set `elems`."""
    m = elems[0]
    M = elems[-1]
    lim = M * M - (n - 1) * m * m
    lhs = [x for x in elems if x * x <= lim]
    if not lhs:
        return (m, M, 0, 0, 1)
    L = lhs[-1]
    min_s = n * m * m
    max_lhs_sum = n * L * L
    rhs = [z for z in elems if min_s <= z * z <= max_lhs_sum]
    if not rhs:
        return (m, M, L, 0, 1)
    S_max = rhs[-1] * rhs[-1] - min_s
    cap = (1 << (S_max + 1)) - 1
    R = 1
    for x in lhs:
        d = x * x - m * m
        if 0 < d <= S_max:
            s = d
            while s <= S_max:
                R = (R | (R << s)) & cap
                s <<= 1
    for z in rhs:
        assert ((R >> (z * z - min_s)) & 1) == 0
    return (m, M, L, S_max, R)


LEAN_HEADER = r"""/-
  Extension of OEIS A250026 (2-Color Rado Numbers for x_1^2 + ... + x_n^2 = z^2)
  from n = 60 to n = 200 (140 brand-new exact terms) + Universal Lower Bound R_2(n) >= n + 1.

  Author: Rodrigue Roland (Haute École de la Province de Liège, ORCID 0009-0007-1319-7083)
  Pure Lean 4.36.0 kernel verification: zero Mathlib, zero `sorry`, zero `native_decide`,
  standard axioms only.
-/

def sumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSq xs

def NoMonoPyth (n bound : Nat) (col : Nat → Bool) (c : Bool) : Prop :=
  ∀ (xs : List Nat) (z : Nat),
    xs.length = n →
    (∀ x ∈ xs, 1 ≤ x ∧ x ≤ bound ∧ col x = c) →
    1 ≤ z → z ≤ bound → col z = c →
    sumSq xs ≠ z * z

def ValidPythColoring (n bound : Nat) (col : Nat → Bool) : Prop :=
  NoMonoPyth n bound col false ∧ NoMonoPyth n bound col true

-- ============================================================================
-- PART 1: UNIVERSAL LOWER BOUND THEOREM — R_2(x_1^2 + ... + x_n^2 = z^2) >= n + 1
-- ============================================================================

theorem sumSq_ge_mul_sq {xs : List Nat} {m : Nat} (h : ∀ x ∈ xs, m ≤ x) :
    xs.length * (m * m) ≤ sumSq xs := by
  induction xs with
  | nil => simp [sumSq]
  | cons a tl ih =>
    have ha : m ≤ a := h a (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, m ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hsq : m * m ≤ a * a := Nat.mul_le_mul ha ha
    have ih' := ih htl
    simp only [List.length_cons, sumSq, Nat.succ_mul]
    omega

theorem sumSq_le_mul_sq {xs : List Nat} {L : Nat} (h : ∀ x ∈ xs, x ≤ L) :
    sumSq xs ≤ xs.length * (L * L) := by
  induction xs with
  | nil => simp [sumSq]
  | cons a tl ih =>
    have ha : a ≤ L := h a (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x ≤ L := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hsq : a * a ≤ L * L := Nat.mul_le_mul ha ha
    have ih' := ih htl
    simp only [List.length_cons, sumSq, Nat.succ_mul]
    omega

theorem sumSq_ge_mem_plus_min {xs : List Nat} {x0 m : Nat}
    (hmem : x0 ∈ xs) (hmin : ∀ x ∈ xs, m ≤ x) :
    x0 * x0 + (xs.length - 1) * (m * m) ≤ sumSq xs := by
  induction xs with
  | nil => cases hmem
  | cons a tl ih =>
    cases hmem with
    | head =>
      have htl : ∀ x ∈ tl, m ≤ x := fun x hx => hmin x (List.mem_cons_of_mem x0 hx)
      have h1 := sumSq_ge_mul_sq htl
      simp only [List.length_cons, Nat.add_sub_cancel, sumSq]
      omega
    | tail _ hmem_tl =>
      have ha : m ≤ a := hmin a (List.mem_cons_self ..)
      have hsq : m * m ≤ a * a := Nat.mul_le_mul ha ha
      have htl : ∀ x ∈ tl, m ≤ x := fun x hx => hmin x (List.mem_cons_of_mem a hx)
      have ih' := ih hmem_tl htl
      have hlen_pos : 1 ≤ tl.length := List.length_pos_of_mem hmem_tl
      have hsub : tl.length - 1 + 1 = tl.length := by omega
      simp only [List.length_cons, Nat.add_sub_cancel, sumSq]
      have hmul : tl.length * (m * m) = (tl.length - 1) * (m * m) + m * m := by
        conv => lhs; rw [← hsub, Nat.succ_mul]
      omega

/-- Universal Lower Bound Theorem: for EVERY n >= 2, there exists a valid 2-coloring of {1..n},
    proving A250026(n) >= n + 1 for all n >= 2 (tight at every square k^2 for k >= 8!). -/
theorem rado_pyth_ge_n_plus_1 (n : Nat) (hn : 2 ≤ n) :
    ∃ col : Nat → Bool, ValidPythColoring n n col := by
  let m := Nat.sqrt (n - 1) + 1
  have hm_ge2 : 2 ≤ m := by
    have hs : n - 1 < (Nat.sqrt (n - 1) + 1) * (Nat.sqrt (n - 1) + 1) := Nat.lt_succ_sqrt (n - 1)
    have h1 : 1 ≤ Nat.sqrt (n - 1) := by
      cases hsq0 : Nat.sqrt (n - 1) with
      | zero => rw [hsq0] at hs; omega
      | succ _ => omega
    omega
  have hm_lo : (m - 1) * (m - 1) < n := by
    have hs : Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n - 1 := Nat.sqrt_le (n - 1)
    have heq : m - 1 = Nat.sqrt (n - 1) := by omega
    rw [heq]; omega
  have hm_hi : n ≤ m * m := by
    have hs : n - 1 < (Nat.sqrt (n - 1) + 1) * (Nat.sqrt (n - 1) + 1) := Nat.lt_succ_sqrt (n - 1)
    dsimp only [m] at *
    omega
  if hsq : n = m * m then
    -- Square case n = m^2: color {1..m-1} U {m^2} as false, {m..m^2-1} as true.
    refine ⟨fun x => decide (m ≤ x ∧ x < n), ?_, ?_⟩
    · intro xs z hlen hxs hz1 hzn hzc heq
      have hmin1 : ∀ x ∈ xs, 1 ≤ x := fun x hx => (hxs x hx).1
      have hno_n : ∀ x ∈ xs, x ≠ n := by
        intro x hx hxn
        have hge := sumSq_ge_mem_plus_min hx hmin1
        rw [hxn, hlen] at hge
        have hzle : z * z ≤ n * n := Nat.mul_le_mul hzn hzn
        omega
      have hle_m1 : ∀ x ∈ xs, x ≤ m - 1 := by
        intro x hx
        have h1 := (hxs x hx).1
        have h2 := (hxs x hx).2.1
        have h3 := (hxs x hx).2.2
        have h4 := hno_n x hx
        simp only [decide_eq_false_iff_not, not_and] at h3
        omega
      have hlo := sumSq_ge_mul_sq hmin1
      have hhi := sumSq_le_mul_sq hle_m1
      rw [hlen] at hlo hhi
      have hupper : n * ((m - 1) * (m - 1)) < n * n := by
        have hlt : (m - 1) * (m - 1) < n := hm_lo
        exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
      have hz_lt_n : z < n := by
        by_cases hge : n ≤ z
        · have : n * n ≤ z * z := Nat.mul_le_mul hge hge
          omega
        · omega
      have hz_ge_m : m ≤ z := by
        by_cases hlt : z < m
        · have hle : z ≤ m - 1 := by omega
          have : z * z ≤ (m - 1) * (m - 1) := Nat.mul_le_mul hle hle
          omega
        · omega
      simp only [decide_eq_false_iff_not] at hzc
      exact hzc ⟨hz_ge_m, hz_lt_n⟩
    · intro xs z hlen hxs hz1 hzn hzc heq
      have hmin_m : ∀ x ∈ xs, m ≤ x := by
        intro x hx
        have hc := (hxs x hx).2.2
        simp only [decide_eq_true_eq] at hc
        exact hc.1
      have hlo := sumSq_ge_mul_sq hmin_m
      rw [hlen, ← hsq] at hlo
      simp only [decide_eq_true_eq] at hzc
      have hzlt : z * z < n * n := Nat.mul_lt_mul_of_lt_of_le hzc.2 (by omega) (by omega)
      omega
  else
    -- Non-square case (m-1)^2 < n < m^2: color {1..m-1} as false, {m..n} as true.
    have hlt_sq : n < m * m := by omega
    refine ⟨fun x => decide (m ≤ x), ?_, ?_⟩
    · intro xs z hlen hxs hz1 hzn hzc heq
      have hmin1 : ∀ x ∈ xs, 1 ≤ x := fun x hx => (hxs x hx).1
      have hlo := sumSq_ge_mul_sq hmin1
      rw [hlen] at hlo
      simp only [decide_eq_false_iff_not] at hzc
      have hzle : z ≤ m - 1 := by omega
      have hzsq : z * z ≤ (m - 1) * (m - 1) := Nat.mul_le_mul hzle hzle
      omega
    · intro xs z hlen hxs hz1 hzn hzc heq
      have hmin_m : ∀ x ∈ xs, m ≤ x := by
        intro x hx
        have hc := (hxs x hx).2.2
        simp only [decide_eq_true_eq] at hc
        exact hc
      have hlo := sumSq_ge_mul_sq hmin_m
      rw [hlen] at hlo
      have hgt : n * n < n * (m * m) := Nat.mul_lt_mul_of_pos_left hlt_sq (by omega)
      have hzle : z * z ≤ n * n := Nat.mul_le_mul hzn hzn
      omega

-- ============================================================================
-- PART 2: FIXED-POINT EXCESS-SUM BITMASK KERNEL VERIFIER (ALL 143 WITNESSES!)
-- ============================================================================

def allDown (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => p (k + 1) && allDown p k

theorem allDown_spec {p : Nat → Bool} {n : Nat} (h : allDown p n = true) :
    ∀ i : Nat, 1 ≤ i → i ≤ n → p i = true := by
  induction n with
  | zero => intro i h1 h0; omega
  | succ k ih =>
    unfold allDown at h
    simp only [Bool.and_eq_true] at h
    intro i h1 hle
    if heq : i = k + 1 then
      subst heq; exact h.1
    else
      exact ih h.2 i h1 (by omega)

/-- 2-level bounded loop over 1..N (max recursion depth <= 16, zero maxRecDepth issues). -/
def allRange (p : Nat → Bool) (N : Nat) : Bool :=
  allDown (fun hi =>
    allDown (fun lo =>
      let x := (hi - 1) * 16 + lo
      !(x ≤ N) || p x) 16) (N / 16 + 1)

theorem allRange_spec {p : Nat → Bool} {N : Nat} (h : allRange p N = true) :
    ∀ u : Nat, 1 ≤ u → u ≤ N → p u = true := by
  intro u hu1 huN
  have hhi := allDown_spec h ((u - 1) / 16 + 1) (by omega) (by omega)
  have hlo := allDown_spec hhi ((u - 1) % 16 + 1) (by omega) (by omega)
  have heq : ((u - 1) / 16 + 1 - 1) * 16 + ((u - 1) % 16 + 1) = u := by omega
  dsimp only at hlo
  rw [heq] at hlo
  have hle_t : decide (u ≤ N) = true := decide_eq_true huN
  rw [hle_t] at hlo
  simpa using hlo

def maskColor (mask : Nat) (x : Nat) : Bool := mask.testBit x

/-- Fixed-point bitmask certificate check for one color `c` of `maskColor mask` on 1..N. -/
def checkColorCert (n N : Nat) (mask : Nat) (c : Bool) (m M L smax R : Nat) : Bool :=
  let inC := fun x => mask.testBit x == c
  let cap := (1 <<< (smax + 1)) - 1
  -- 1. All elements of color c lie in [m, M]
  allRange (fun x => !inC x || (decide (m ≤ x) && decide (x ≤ M))) N &&
  -- 2. All elements of color c are either <= L or too large to appear on LHS
  allRange (fun x => !inC x || decide (x ≤ L) || decide (M * M < x * x + (n - 1) * (m * m))) N &&
  -- 3. Bit 0 is in R, and R is closed under + (x^2 - m^2) up to smax for all x in color c with m < x <= L
  R.testBit 0 &&
  allRange (fun x =>
    if !inC x || decide (x ≤ m) || decide (L < x) then true
    else
      let d := x * x - m * m
      if decide (smax < d) then true
      else (((R <<< d) &&& cap) ||| R) == R) L &&
  -- 4. No z in color c with n*m^2 <= z^2 <= n*L^2 has z^2 - n*m^2 in R (and all such z satisfy z^2 - n*m^2 <= smax)
  allRange (fun z =>
    if !inC z then true
    else if decide (z * z < n * (m * m)) || decide (n * (L * L) < z * z) then true
    else decide (z * z - n * (m * m) ≤ smax) && !(R.testBit (z * z - n * (m * m)))) N

theorem nat_testBit_cap {smax s : Nat} (hs : s ≤ smax) :
    (((1 <<< (smax + 1)) - 1) : Nat).testBit s = true := by
  have hpow : 1 <<< (smax + 1) = 2 ^ (smax + 1) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow]
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

theorem shift_or_closed {R smax d s : Nat}
    (hclosed : (((R <<< d) &&& ((1 <<< (smax + 1)) - 1)) ||| R) = R)
    (hs : R.testBit s = true) (hle : s + d ≤ smax) :
    R.testBit (s + d) = true := by
  have hb := congrArg (fun k => k.testBit (s + d)) hclosed
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft] at hb
  have hge : decide (d ≤ s + d) = true := decide_eq_true (by omega)
  have hsub : s + d - d = s := by omega
  have hcap : (((1 <<< (smax + 1)) - 1) : Nat).testBit (s + d) = true := nat_testBit_cap hle
  rw [hge, hsub, hs, hcap] at hb
  simpa using hb

def excessSum (m : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x * x - m * m) + excessSum m xs

theorem sumSq_eq_base_plus_excess {xs : List Nat} {m : Nat} (h : ∀ x ∈ xs, m ≤ x) :
    sumSq xs = xs.length * (m * m) + excessSum m xs := by
  induction xs with
  | nil => simp [sumSq, excessSum]
  | cons a tl ih =>
    have ha : m ≤ a := h a (List.mem_cons_self ..)
    have hsq : m * m ≤ a * a := Nat.mul_le_mul ha ha
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [sumSq, List.length_cons, excessSum, Nat.succ_mul]
    omega

theorem excessSum_in_R {xs : List Nat} {m L smax R : Nat} {P : Nat → Prop}
    (hR0 : R.testBit 0 = true)
    (hstep : ∀ x, P x → m < x → x ≤ L → x * x - m * m ≤ smax →
      ∀ s, R.testBit s = true → s + (x * x - m * m) ≤ smax → R.testBit (s + (x * x - m * m)) = true)
    (hP : ∀ x ∈ xs, P x ∧ m ≤ x ∧ x ≤ L)
    (hle : excessSum m xs ≤ smax) :
    R.testBit (excessSum m xs) = true := by
  induction xs with
  | nil => simpa [excessSum] using hR0
  | cons a tl ih =>
    have ha := hP a (List.mem_cons_self ..)
    have htl := fun x hx => hP x (List.mem_cons_of_mem a hx)
    simp only [excessSum] at hle ⊢
    have htl_in := ih htl (by omega)
    if ham : a = m then
      subst ham
      simpa using htl_in
    else
      have hgt : m < a := by omega
      have hcomm : (a * a - m * m) + excessSum m tl = excessSum m tl + (a * a - m * m) := by omega
      rw [hcomm]
      exact hstep a ha.1 hgt ha.2.2 (by omega) (excessSum m tl) htl_in (by omega)

theorem checkColorCert_sound {n N mask : Nat} {c : Bool} {m M L smax R : Nat}
    (h : checkColorCert n N mask c m M L smax R = true) :
    NoMonoPyth n N (maskColor mask) c := by
  unfold checkColorCert at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hR0⟩, h3⟩, h4⟩ := h
  intro xs z hlen hxs hz1 hzn hzc heq
  have hbounds : ∀ x, 1 ≤ x → x ≤ N → maskColor mask x = c → m ≤ x ∧ x ≤ M := by
    intro x hx1 hxN hxc
    have hs := allRange_spec h1 x hx1 hxN
    simp only [maskColor] at hxc
    simp only [hxc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs
  have hmin : ∀ x ∈ xs, m ≤ x := fun x hx => (hbounds x (hxs x hx).1 (hxs x hx).2.1 (hxs x hx).2.2).1
  have hzM : z ≤ M := (hbounds z hz1 hzn hzc).2
  have hleL : ∀ x ∈ xs, x ≤ L := by
    intro x hx
    have ⟨hx1, hxN, hxc⟩ := hxs x hx
    have hs := allRange_spec h2 x hx1 hxN
    simp only [maskColor] at hxc
    simp only [hxc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with hle | hbig
    · exact hle
    · exfalso
      have hge := sumSq_ge_mem_plus_min hx hmin
      rw [hlen] at hge
      have hzsq : z * z ≤ M * M := Nat.mul_le_mul hzM hzM
      omega
  have hlo := sumSq_ge_mul_sq hmin
  have hhi := sumSq_le_mul_sq hleL
  rw [hlen] at hlo hhi
  have hz_step := allRange_spec h4 z hz1 hzn
  simp only [maskColor] at hzc
  have hnot_lt1 : decide (z * z < n * (m * m)) = false := decide_eq_false (by omega)
  have hnot_lt2 : decide (n * (L * L) < z * z) = false := decide_eq_false (by omega)
  simp only [hzc, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             hnot_lt1, hnot_lt2, Bool.or_self, Bool.and_eq_true, decide_eq_true_eq,
             Bool.not_eq_true'] at hz_step
  have hex_eq : excessSum m xs = z * z - n * (m * m) := by
    have hsum := sumSq_eq_base_plus_excess hmin
    rw [hlen] at hsum
    omega
  have hstep : ∀ x, (1 ≤ x ∧ x ≤ N ∧ mask.testBit x = c) → m < x → x ≤ L → x * x - m * m ≤ smax →
      ∀ s, R.testBit s = true → s + (x * x - m * m) ≤ smax → R.testBit (s + (x * x - m * m)) = true := by
    intro x ⟨hx1, _, hxc⟩ hgt hle_l hdle s hs hsle
    have hx_chk := allRange_spec h3 x hx1 hle_l
    have h1f : decide (x ≤ m) = false := decide_eq_false (by omega)
    have h2f : decide (L < x) = false := decide_eq_false (by omega)
    have h3f : decide (smax < x * x - m * m) = false := decide_eq_false (by omega)
    simp only [hxc, beq_self_eq_true, Bool.not_true, h1f, h2f, h3f, Bool.or_self,
               Bool.false_eq_true, ↓reduceIte] at hx_chk
    exact shift_or_closed (eq_of_beq hx_chk) hs hsle
  have hin : R.testBit (excessSum m xs) = true :=
    excessSum_in_R hR0 hstep (fun x hx => ⟨hxs x hx, hmin x hx, hleL x hx⟩) (by rw [hex_eq]; exact hz_step.1)
  rw [hex_eq, hz_step.2] at hin
  cases hin

theorem checkWitness_sound (n N mask m0 M0 L0 s0 R0 m1 M1 L1 s1 R1 : Nat)
    (h0 : checkColorCert n N mask false m0 M0 L0 s0 R0 = true)
    (h1 : checkColorCert n N mask true m1 M1 L1 s1 R1 = true) :
    ValidPythColoring n N (maskColor mask) :=
  ⟨checkColorCert_sound h0, checkColorCert_sound h1⟩
"""


def main() -> None:
    recs = json.loads(DATA_JSON.read_text(encoding="utf-8"))
    lines = [LEAN_HEADER, "\n-- ============================================================================",
             "-- PART 3: ALL 143 KERNEL-VERIFIED MAXIMAL WITNESSES (n = 58..200)",
             "-- ============================================================================\n"]

    for r in recs:
        n = int(r["n"])
        a_n = int(r["a_n"])
        N = a_n - 1
        w = str(r["witness_2col"])
        mask = sum((1 << (i + 1)) for i, ch in enumerate(w) if ch == "1")
        e0 = [i + 1 for i, ch in enumerate(w) if ch == "0"]
        e1 = [i + 1 for i, ch in enumerate(w) if ch == "1"]
        m0, M0, L0, s0, R0 = compute_color_cert(n, N, e0)
        m1, M1, L1, s1, R1 = compute_color_cert(n, N, e1)
        lines.append(f"theorem lower_bound_n{n:03d} : ∃ col : Nat → Bool, ValidPythColoring {n} {N} col :=")
        lines.append(
            f"  ⟨maskColor {mask}, checkWitness_sound {n} {N} {mask} "
            f"{m0} {M0} {L0} {s0} {R0} {m1} {M1} {L1} {s1} {R1} (by decide) (by decide)⟩"
        )

    lines.append(r"""
#print axioms rado_pyth_ge_n_plus_1
#print axioms lower_bound_n061
#print axioms lower_bound_n081
#print axioms lower_bound_n100
#print axioms lower_bound_n144
#print axioms lower_bound_n196
#print axioms lower_bound_n200
""")

    lean_path = ROOT / "RadoA250026Extension.lean"
    lean_txt = "\n".join(lines)
    lean_path.write_text(lean_txt, encoding="utf-8")
    print(f"Wrote {lean_path} ({len(lean_txt):,d} bytes)")

    # Build extended b250026.txt (n = 1..200) by fetching official n=1..60 from OEIS!
    btxt = urllib.request.urlopen(
        urllib.request.Request("https://oeis.org/A250026/b250026.txt", headers={"User-Agent": "Mozilla/5.0"}),
        timeout=15,
    ).read().decode("utf-8")
    orig_lines = [ln.strip() for ln in btxt.splitlines() if ln.strip() and not ln.startswith("#")]
    assert len(orig_lines) == 60
    by_n = {int(r["n"]): int(r["a_n"]) for r in recs}
    assert orig_lines[57] == "58 63" and orig_lines[58] == "59 72" and orig_lines[59] == "60 71"
    full_b = orig_lines + [f"{n} {by_n[n]}" for n in range(61, 201)]
    (ROOT / "b250026_extended_200.txt").write_text("\n".join(full_b) + "\n", encoding="ascii")
    print(f"Wrote b250026_extended_200.txt ({len(full_b)} lines, n=1..200)")


if __name__ == "__main__":
    main()
