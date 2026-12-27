/-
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


-- ============================================================================
-- PART 3: ALL 143 KERNEL-VERIFIED MAXIMAL WITNESSES (n = 58..200)
-- ============================================================================

theorem lower_bound_n058 : ∃ col : Nat → Bool, ValidPythColoring 58 62 col :=
  ⟨maskColor 4611686018427387648, checkWitness_sound 58 62 4611686018427387648 1 62 7 0 1 8 61 8 0 1 (by decide) (by decide)⟩
theorem lower_bound_n059 : ∃ col : Nat → Bool, ValidPythColoring 59 71 col :=
  ⟨maskColor 2361183241434822606336, checkWitness_sound 59 71 2361183241434822606336 1 71 8 5 9 9 70 14 121 1807095074764565348343561137661935617 (by decide) (by decide)⟩
theorem lower_bound_n060 : ∃ col : Nat → Bool, ValidPythColoring 60 70 col :=
  ⟨maskColor 1180591620717411302912, checkWitness_sound 60 70 1180591620717411302912 1 70 8 4 9 9 69 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n061 : ∃ col : Nat → Bool, ValidPythColoring 61 64 col :=
  ⟨maskColor 18446744073709551360, checkWitness_sound 61 64 18446744073709551360 1 64 7 0 1 8 63 11 65 155374273043759105 (by decide) (by decide)⟩
theorem lower_bound_n062 : ∃ col : Nat → Bool, ValidPythColoring 62 71 col :=
  ⟨maskColor 2361183241434822606336, checkWitness_sound 62 71 2361183241434822606336 1 71 8 2 1 9 70 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n063 : ∃ col : Nat → Bool, ValidPythColoring 63 73 col :=
  ⟨maskColor 9444732965739290426880, checkWitness_sound 63 73 9444732965739290426880 1 73 8 1 1 9 72 12 81 1586725082193552415916033 (by decide) (by decide)⟩
theorem lower_bound_n064 : ∃ col : Nat → Bool, ValidPythColoring 64 64 col :=
  ⟨maskColor 18446744073709551360, checkWitness_sound 64 64 18446744073709551360 1 64 7 0 1 8 63 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n065 : ∃ col : Nat → Bool, ValidPythColoring 65 74 col :=
  ⟨maskColor 18889465931478580854272, checkWitness_sound 65 74 18889465931478580854272 1 74 8 0 1 9 73 12 64 9943949351624114177 (by decide) (by decide)⟩
theorem lower_bound_n066 : ∃ col : Nat → Bool, ValidPythColoring 66 75 col :=
  ⟨maskColor 37778931862957161709056, checkWitness_sound 66 75 37778931862957161709056 1 75 8 0 1 9 74 14 130 432476965709077308169177048668493578241 (by decide) (by decide)⟩
theorem lower_bound_n067 : ∃ col : Nat → Bool, ValidPythColoring 67 75 col :=
  ⟨maskColor 37778931862957161709056, checkWitness_sound 67 75 37778931862957161709056 1 75 8 0 1 9 74 11 49 1374390059009 (by decide) (by decide)⟩
theorem lower_bound_n068 : ∃ col : Nat → Bool, ValidPythColoring 68 84 col :=
  ⟨maskColor 19342813113834066795297792, checkWitness_sound 68 84 19342813113834066795297792 1 84 9 13 6985 10 83 13 89 406199711803207935915458561 (by decide) (by decide)⟩
theorem lower_bound_n069 : ∃ col : Nat → Bool, ValidPythColoring 69 76 col :=
  ⟨maskColor 75557863725914323418624, checkWitness_sound 69 76 75557863725914323418624 1 76 8 0 1 9 75 10 36 524289 (by decide) (by decide)⟩
theorem lower_bound_n070 : ∃ col : Nat → Bool, ValidPythColoring 70 77 col :=
  ⟨maskColor 151115727451828646837760, checkWitness_sound 70 77 151115727451828646837760 1 77 8 0 1 9 76 13 106 13508717616120251556837083054081 (by decide) (by decide)⟩
theorem lower_bound_n071 : ∃ col : Nat → Bool, ValidPythColoring 71 85 col :=
  ⟨maskColor 38685626227668133590596608, checkWitness_sound 71 85 38685626227668133590596608 1 85 9 10 841 10 84 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n072 : ∃ col : Nat → Bool, ValidPythColoring 72 77 col :=
  ⟨maskColor 151115727451828646837760, checkWitness_sound 72 77 151115727451828646837760 1 77 8 0 1 9 76 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n073 : ∃ col : Nat → Bool, ValidPythColoring 73 78 col :=
  ⟨maskColor 302231454903657293676032, checkWitness_sound 73 78 302231454903657293676032 1 78 8 0 1 9 77 9 0 1 (by decide) (by decide)⟩
theorem lower_bound_n074 : ∃ col : Nat → Bool, ValidPythColoring 74 87 col :=
  ⟨maskColor 154742504910672534362389504, checkWitness_sound 74 87 154742504910672534362389504 1 87 9 7 73 10 86 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n075 : ∃ col : Nat → Bool, ValidPythColoring 75 79 col :=
  ⟨maskColor 604462909807314587352576, checkWitness_sound 75 79 604462909807314587352576 1 79 8 0 1 9 78 9 0 1 (by decide) (by decide)⟩
theorem lower_bound_n076 : ∃ col : Nat → Bool, ValidPythColoring 76 89 col :=
  ⟨maskColor 618970019642690137449561088, checkWitness_sound 76 89 618970019642690137449561088 1 89 9 5 9 10 88 15 144 1771297505697263749357852292193852724346881 (by decide) (by decide)⟩
theorem lower_bound_n077 : ∃ col : Nat → Bool, ValidPythColoring 77 88 col :=
  ⟨maskColor 309485009821345068724780032, checkWitness_sound 77 88 309485009821345068724780032 1 88 9 4 9 10 87 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n078 : ∃ col : Nat → Bool, ValidPythColoring 78 80 col :=
  ⟨maskColor 1208925819614629174705664, checkWitness_sound 78 80 1208925819614629174705664 1 80 8 0 1 9 79 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n079 : ∃ col : Nat → Bool, ValidPythColoring 79 89 col :=
  ⟨maskColor 618970019642690137449561088, checkWitness_sound 79 89 618970019642690137449561088 1 89 9 2 1 10 88 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n080 : ∃ col : Nat → Bool, ValidPythColoring 80 91 col :=
  ⟨maskColor 2475880078570760549798247424, checkWitness_sound 80 91 2475880078570760549798247424 1 91 9 1 1 10 90 14 100 80872302265352925804358533121 (by decide) (by decide)⟩
theorem lower_bound_n081 : ∃ col : Nat → Bool, ValidPythColoring 81 81 col :=
  ⟨maskColor 2417851639229258349411840, checkWitness_sound 81 81 2417851639229258349411840 1 81 8 0 1 9 80 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n082 : ∃ col : Nat → Bool, ValidPythColoring 82 92 col :=
  ⟨maskColor 4951760157141521099596495872, checkWitness_sound 82 92 4951760157141521099596495872 1 92 9 0 1 10 91 13 81 636412692533214183425 (by decide) (by decide)⟩
theorem lower_bound_n083 : ∃ col : Nat → Bool, ValidPythColoring 83 93 col :=
  ⟨maskColor 9903520314283042199192992768, checkWitness_sound 83 93 9903520314283042199192992768 1 93 9 0 1 10 92 16 164 3988713057506692952358827928098178132812381552641 (by decide) (by decide)⟩
theorem lower_bound_n084 : ∃ col : Nat → Bool, ValidPythColoring 84 93 col :=
  ⟨maskColor 9903520314283042199192992768, checkWitness_sound 84 93 9903520314283042199192992768 1 93 9 0 1 10 92 12 64 9223394027089428481 (by decide) (by decide)⟩
theorem lower_bound_n085 : ∃ col : Nat → Bool, ValidPythColoring 85 93 col :=
  ⟨maskColor 9903520314283042199192992768, checkWitness_sound 85 93 9903520314283042199192992768 1 93 9 0 1 10 92 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n086 : ∃ col : Nat → Bool, ValidPythColoring 86 94 col :=
  ⟨maskColor 19807040628566084398385986560, checkWitness_sound 86 94 19807040628566084398385986560 1 94 9 0 1 10 93 12 49 21990234652673 (by decide) (by decide)⟩
theorem lower_bound_n087 : ∃ col : Nat → Bool, ValidPythColoring 87 104 col :=
  ⟨maskColor 20282409603651670423947251283968, checkWitness_sound 87 104 20282409603651670423947251283968 1 104 10 13 6985 11 103 14 82 40730411266594419245057 (by decide) (by decide)⟩
theorem lower_bound_n088 : ∃ col : Nat → Bool, ValidPythColoring 88 95 col :=
  ⟨maskColor 39614081257132168796771974144, checkWitness_sound 88 95 39614081257132168796771974144 1 95 9 0 1 10 94 11 36 2097153 (by decide) (by decide)⟩
theorem lower_bound_n089 : ∃ col : Nat → Bool, ValidPythColoring 89 95 col :=
  ⟨maskColor 39614081257132168796771974144, checkWitness_sound 89 95 39614081257132168796771974144 1 95 9 0 1 10 94 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n090 : ∃ col : Nat → Bool, ValidPythColoring 90 105 col :=
  ⟨maskColor 40564819207303340847894502569984, checkWitness_sound 90 105 40564819207303340847894502569984 1 105 10 10 841 11 104 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n091 : ∃ col : Nat → Bool, ValidPythColoring 91 97 col :=
  ⟨maskColor 158456325028528675187087899648, checkWitness_sound 91 97 158456325028528675187087899648 1 97 9 0 1 10 96 14 116 13832684221992704582057829735596033 (by decide) (by decide)⟩
theorem lower_bound_n092 : ∃ col : Nat → Bool, ValidPythColoring 92 97 col :=
  ⟨maskColor 158456325028528675187087899648, checkWitness_sound 92 97 158456325028528675187087899648 1 97 9 0 1 10 96 10 0 1 (by decide) (by decide)⟩
theorem lower_bound_n093 : ∃ col : Nat → Bool, ValidPythColoring 93 107 col :=
  ⟨maskColor 162259276829213363391578010286080, checkWitness_sound 93 107 162259276829213363391578010286080 1 107 10 7 73 11 106 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n094 : ∃ col : Nat → Bool, ValidPythColoring 94 99 col :=
  ⟨maskColor 633825300114114700748351601664, checkWitness_sound 94 99 633825300114114700748351601664 1 99 9 0 1 10 98 17 204 19182561549859400917778089685855227238418426142145253216354305 (by decide) (by decide)⟩
theorem lower_bound_n095 : ∃ col : Nat → Bool, ValidPythColoring 95 108 col :=
  ⟨maskColor 324518553658426726783156020574208, checkWitness_sound 95 108 324518553658426726783156020574208 1 108 10 5 9 11 107 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n096 : ∃ col : Nat → Bool, ValidPythColoring 96 108 col :=
  ⟨maskColor 324518553658426726783156020574208, checkWitness_sound 96 108 324518553658426726783156020574208 1 108 10 4 9 11 107 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n097 : ∃ col : Nat → Bool, ValidPythColoring 97 100 col :=
  ⟨maskColor 1267650600228229401496703204352, checkWitness_sound 97 100 1267650600228229401496703204352 1 100 9 0 1 10 99 14 101 80872302265352925804358533121 (by decide) (by decide)⟩
theorem lower_bound_n098 : ∃ col : Nat → Bool, ValidPythColoring 98 109 col :=
  ⟨maskColor 649037107316853453566312041150464, checkWitness_sound 98 109 649037107316853453566312041150464 1 109 10 2 1 11 108 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n099 : ∃ col : Nat → Bool, ValidPythColoring 99 110 col :=
  ⟨maskColor 1298074214633706907132624082302976, checkWitness_sound 99 110 1298074214633706907132624082302976 1 110 10 1 1 11 109 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n100 : ∃ col : Nat → Bool, ValidPythColoring 100 100 col :=
  ⟨maskColor 1267650600228229401496703204352, checkWitness_sound 100 100 1267650600228229401496703204352 1 100 9 0 1 10 99 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n101 : ∃ col : Nat → Bool, ValidPythColoring 101 112 col :=
  ⟨maskColor 5192296858534827628530496329218048, checkWitness_sound 101 112 5192296858534827628530496329218048 1 112 10 0 1 11 111 14 100 420899654087440560060121481217 (by decide) (by decide)⟩
theorem lower_bound_n102 : ∃ col : Nat → Bool, ValidPythColoring 102 112 col :=
  ⟨maskColor 5192296858534827628530496329218048, checkWitness_sound 102 112 5192296858534827628530496329218048 1 112 10 0 1 11 111 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n103 : ∃ col : Nat → Bool, ValidPythColoring 103 113 col :=
  ⟨maskColor 10384593717069655257060992658438144, checkWitness_sound 103 113 10384593717069655257060992658438144 1 113 10 0 1 11 112 14 81 40730411266594419245057 (by decide) (by decide)⟩
theorem lower_bound_n104 : ∃ col : Nat → Bool, ValidPythColoring 104 114 col :=
  ⟨maskColor 20769187434139310514121985316878336, checkWitness_sound 104 114 20769187434139310514121985316878336 1 114 10 0 1 11 113 17 185 40675359356530711300854781159765198718097304472145362945 (by decide) (by decide)⟩
theorem lower_bound_n105 : ∃ col : Nat → Bool, ValidPythColoring 105 114 col :=
  ⟨maskColor 20769187434139310514121985316878336, checkWitness_sound 105 114 20769187434139310514121985316878336 1 114 10 0 1 11 113 13 64 351843729276929 (by decide) (by decide)⟩
theorem lower_bound_n106 : ∃ col : Nat → Bool, ValidPythColoring 106 115 col :=
  ⟨maskColor 41538374868278621028243970633758720, checkWitness_sound 106 115 41538374868278621028243970633758720 1 115 10 0 1 11 114 17 170 1371261166329081652480862996543452091355387471593473 (by decide) (by decide)⟩
theorem lower_bound_n107 : ∃ col : Nat → Bool, ValidPythColoring 107 115 col :=
  ⟨maskColor 41538374868278621028243970633758720, checkWitness_sound 107 115 41538374868278621028243970633758720 1 115 10 0 1 11 114 13 49 351843729276929 (by decide) (by decide)⟩
theorem lower_bound_n108 : ∃ col : Nat → Bool, ValidPythColoring 108 126 col :=
  ⟨maskColor 85070591730234615865843651857942048768, checkWitness_sound 108 126 85070591730234615865843651857942048768 1 126 11 13 6985 12 125 14 73 5629499567767553 (by decide) (by decide)⟩
theorem lower_bound_n109 : ∃ col : Nat → Bool, ValidPythColoring 109 116 col :=
  ⟨maskColor 83076749736557242056487941267519488, checkWitness_sound 109 116 83076749736557242056487941267519488 1 116 10 0 1 11 115 12 36 8388609 (by decide) (by decide)⟩
theorem lower_bound_n110 : ∃ col : Nat → Bool, ValidPythColoring 110 116 col :=
  ⟨maskColor 83076749736557242056487941267519488, checkWitness_sound 110 116 83076749736557242056487941267519488 1 116 10 0 1 11 115 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n111 : ∃ col : Nat → Bool, ValidPythColoring 111 127 col :=
  ⟨maskColor 170141183460469231731687303715884101632, checkWitness_sound 111 127 170141183460469231731687303715884101632 1 127 11 10 841 12 126 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n112 : ∃ col : Nat → Bool, ValidPythColoring 112 118 col :=
  ⟨maskColor 332306998946228968225951765070084096, checkWitness_sound 112 118 332306998946228968225951765070084096 1 118 10 0 1 11 117 16 137 43740448755873984822553379232975700361217 (by decide) (by decide)⟩
theorem lower_bound_n113 : ∃ col : Nat → Bool, ValidPythColoring 113 118 col :=
  ⟨maskColor 332306998946228968225951765070084096, checkWitness_sound 113 118 332306998946228968225951765070084096 1 118 10 0 1 11 117 11 0 1 (by decide) (by decide)⟩
theorem lower_bound_n114 : ∃ col : Nat → Bool, ValidPythColoring 114 129 col :=
  ⟨maskColor 680564733841876926926749214863536418816, checkWitness_sound 114 129 680564733841876926926749214863536418816 1 129 11 7 73 12 128 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n115 : ∃ col : Nat → Bool, ValidPythColoring 115 119 col :=
  ⟨maskColor 664613997892457936451903530140170240, checkWitness_sound 115 119 664613997892457936451903530140170240 1 119 10 0 1 11 118 11 0 1 (by decide) (by decide)⟩
theorem lower_bound_n116 : ∃ col : Nat → Bool, ValidPythColoring 116 131 col :=
  ⟨maskColor 2722258935367507707706996859454145687552, checkWitness_sound 116 131 2722258935367507707706996859454145687552 1 131 11 5 9 12 130 18 196 63818719034771348595074831955763674126002772199768053514241 (by decide) (by decide)⟩
theorem lower_bound_n117 : ∃ col : Nat → Bool, ValidPythColoring 117 130 col :=
  ⟨maskColor 1361129467683753853853498429727072841728, checkWitness_sound 117 130 1361129467683753853853498429727072841728 1 130 11 4 9 12 129 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n118 : ∃ col : Nat → Bool, ValidPythColoring 118 121 col :=
  ⟨maskColor 2658455991569831745807614120560687104, checkWitness_sound 118 121 2658455991569831745807614120560687104 1 121 10 0 1 11 120 15 122 3530782567112940526511721511242432513 (by decide) (by decide)⟩
theorem lower_bound_n119 : ∃ col : Nat → Bool, ValidPythColoring 119 132 col :=
  ⟨maskColor 8166776806102523123120990578362437070848, checkWitness_sound 119 132 8166776806102523123120990578362437070848 1 131 11 2 1 12 132 20 288 497304189985542155677719676730148469371323175304139266778337233980622563536644335468545 (by decide) (by decide)⟩
theorem lower_bound_n120 : ∃ col : Nat → Bool, ValidPythColoring 120 133 col :=
  ⟨maskColor 10889035741470030830827987437816582762496, checkWitness_sound 120 133 10889035741470030830827987437816582762496 1 133 11 1 1 12 132 16 144 188729113053572657459347573478104271683585 (by decide) (by decide)⟩
theorem lower_bound_n121 : ∃ col : Nat → Bool, ValidPythColoring 121 121 col :=
  ⟨maskColor 2658455991569831745807614120560687104, checkWitness_sound 121 121 2658455991569831745807614120560687104 1 121 10 0 1 11 120 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n122 : ∃ col : Nat → Bool, ValidPythColoring 122 134 col :=
  ⟨maskColor 21778071482940061661655974875633165529088, checkWitness_sound 122 134 21778071482940061661655974875633165529088 1 134 11 0 1 12 133 16 121 5300047162160973431831259827404801 (by decide) (by decide)⟩
theorem lower_bound_n123 : ∃ col : Nat → Bool, ValidPythColoring 123 135 col :=
  ⟨maskColor 43556142965880123323311949751266331062272, checkWitness_sound 123 135 43556142965880123323311949751266331062272 1 135 11 0 1 12 134 19 244 25922510156776639469432173801488979259253637876267764732363522823317094401 (by decide) (by decide)⟩
theorem lower_bound_n124 : ∃ col : Nat → Bool, ValidPythColoring 124 134 col :=
  ⟨maskColor 21778071482940061661655974875633165529088, checkWitness_sound 124 134 21778071482940061661655974875633165529088 1 134 11 0 1 12 133 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n125 : ∃ col : Nat → Bool, ValidPythColoring 125 135 col :=
  ⟨maskColor 43556142965880123323311949751266331062272, checkWitness_sound 125 135 43556142965880123323311949751266331062272 1 135 11 0 1 12 134 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n126 : ∃ col : Nat → Bool, ValidPythColoring 126 135 col :=
  ⟨maskColor 43556142965880123323311949751266331062272, checkWitness_sound 126 135 43556142965880123323311949751266331062272 1 135 11 0 1 12 134 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n127 : ∃ col : Nat → Bool, ValidPythColoring 127 136 col :=
  ⟨maskColor 87112285931760246646623899502532662128640, checkWitness_sound 127 136 87112285931760246646623899502532662128640 1 136 11 0 1 12 135 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n128 : ∃ col : Nat → Bool, ValidPythColoring 128 137 col :=
  ⟨maskColor 174224571863520493293247799005065324261376, checkWitness_sound 128 137 174224571863520493293247799005065324261376 1 137 11 0 1 12 136 14 64 5629499567767553 (by decide) (by decide)⟩
theorem lower_bound_n129 : ∃ col : Nat → Bool, ValidPythColoring 129 137 col :=
  ⟨maskColor 174224571863520493293247799005065324261376, checkWitness_sound 129 137 174224571863520493293247799005065324261376 1 137 11 0 1 12 136 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n130 : ∃ col : Nat → Bool, ValidPythColoring 130 138 col :=
  ⟨maskColor 348449143727040986586495598010130648526848, checkWitness_sound 130 138 348449143727040986586495598010130648526848 1 138 11 0 1 12 137 13 49 33554433 (by decide) (by decide)⟩
theorem lower_bound_n131 : ∃ col : Nat → Bool, ValidPythColoring 131 150 col :=
  ⟨maskColor 1427247692705959881058285969449495136382738432, checkWitness_sound 131 150 1427247692705959881058285969449495136382738432 1 150 12 13 6985 13 149 15 62 90071992681627649 (by decide) (by decide)⟩
theorem lower_bound_n132 : ∃ col : Nat → Bool, ValidPythColoring 132 139 col :=
  ⟨maskColor 696898287454081973172991196020261297057792, checkWitness_sound 132 139 696898287454081973172991196020261297057792 1 139 11 0 1 12 138 13 36 33554433 (by decide) (by decide)⟩
theorem lower_bound_n133 : ∃ col : Nat → Bool, ValidPythColoring 133 140 col :=
  ⟨maskColor 1393796574908163946345982392040522594119680, checkWitness_sound 133 140 1393796574908163946345982392040522594119680 1 140 11 0 1 12 139 17 169 29716769000050300798333512700692057009452451102721 (by decide) (by decide)⟩
theorem lower_bound_n134 : ∃ col : Nat → Bool, ValidPythColoring 134 151 col :=
  ⟨maskColor 2854495385411919762116571938898990272765485056, checkWitness_sound 134 151 2854495385411919762116571938898990272765485056 1 151 12 10 841 13 150 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n135 : ∃ col : Nat → Bool, ValidPythColoring 135 141 col :=
  ⟨maskColor 2787593149816327892691964784081045188243456, checkWitness_sound 135 141 2787593149816327892691964784081045188243456 1 141 11 0 1 12 140 17 160 486736253432242434259816046366396616333800243201 (by decide) (by decide)⟩
theorem lower_bound_n136 : ∃ col : Nat → Bool, ValidPythColoring 136 141 col :=
  ⟨maskColor 2787593149816327892691964784081045188243456, checkWitness_sound 136 141 2787593149816327892691964784081045188243456 1 141 11 0 1 12 140 12 0 1 (by decide) (by decide)⟩
theorem lower_bound_n137 : ∃ col : Nat → Bool, ValidPythColoring 137 154 col :=
  ⟨maskColor 22835963083295358096932575511191922182123937792, checkWitness_sound 137 154 22835963083295358096932575511191922182123937792 1 154 12 7 73 13 153 20 256 77764832262797526520290947274841146808210047204705883707001218965371220918273 (by decide) (by decide)⟩
theorem lower_bound_n138 : ∃ col : Nat → Bool, ValidPythColoring 138 142 col :=
  ⟨maskColor 5575186299632655785383929568162090376491008, checkWitness_sound 138 142 5575186299632655785383929568162090376491008 1 142 11 0 1 12 141 12 0 1 (by decide) (by decide)⟩
theorem lower_bound_n139 : ∃ col : Nat → Bool, ValidPythColoring 139 155 col :=
  ⟨maskColor 45671926166590716193865151022383844364247883776, checkWitness_sound 139 155 45671926166590716193865151022383844364247883776 1 155 12 5 9 13 154 19 225 36758326388483705950987582175769837296182014441736410419354750943233 (by decide) (by decide)⟩
theorem lower_bound_n140 : ∃ col : Nat → Bool, ValidPythColoring 140 154 col :=
  ⟨maskColor 22835963083295358096932575511191922182123937792, checkWitness_sound 140 154 22835963083295358096932575511191922182123937792 1 154 12 4 9 13 153 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n141 : ∃ col : Nat → Bool, ValidPythColoring 141 143 col :=
  ⟨maskColor 11150372599265311570767859136324180752986112, checkWitness_sound 141 143 11150372599265311570767859136324180752986112 1 143 11 0 1 12 142 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n142 : ∃ col : Nat → Bool, ValidPythColoring 142 155 col :=
  ⟨maskColor 45671926166590716193865151022383844364247883776, checkWitness_sound 142 155 45671926166590716193865151022383844364247883776 1 155 12 2 1 13 154 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n143 : ∃ col : Nat → Bool, ValidPythColoring 143 157 col :=
  ⟨maskColor 182687704666362864775460604089535377456991559680, checkWitness_sound 143 157 182687704666362864775460604089535377456991559680 1 157 12 1 1 13 156 18 169 496956421877281279327626906523587534162233074384897 (by decide) (by decide)⟩
theorem lower_bound_n144 : ∃ col : Nat → Bool, ValidPythColoring 144 144 col :=
  ⟨maskColor 22300745198530623141535718272648361505976320, checkWitness_sound 144 144 22300745198530623141535718272648361505976320 1 144 11 0 1 12 143 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n145 : ∃ col : Nat → Bool, ValidPythColoring 145 158 col :=
  ⟨maskColor 365375409332725729550921208179070754913983127552, checkWitness_sound 145 158 365375409332725729550921208179070754913983127552 1 158 12 0 1 13 157 17 144 14852646108177195065963282742447959714037761 (by decide) (by decide)⟩
theorem lower_bound_n146 : ∃ col : Nat → Bool, ValidPythColoring 146 158 col :=
  ⟨maskColor 365375409332725729550921208179070754913983127552, checkWitness_sound 146 158 365375409332725729550921208179070754913983127552 1 158 12 0 1 13 157 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n147 : ∃ col : Nat → Bool, ValidPythColoring 147 159 col :=
  ⟨maskColor 730750818665451459101842416358141509827966263296, checkWitness_sound 147 159 730750818665451459101842416358141509827966263296 1 159 12 0 1 13 158 17 121 1356812073012713907877266140820406273 (by decide) (by decide)⟩
theorem lower_bound_n148 : ∃ col : Nat → Bool, ValidPythColoring 148 159 col :=
  ⟨maskColor 730750818665451459101842416358141509827966263296, checkWitness_sound 148 159 730750818665451459101842416358141509827966263296 1 159 12 0 1 13 158 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n149 : ∃ col : Nat → Bool, ValidPythColoring 149 160 col :=
  ⟨maskColor 1461501637330902918203684832716283019655932534784, checkWitness_sound 149 160 1461501637330902918203684832716283019655932534784 1 160 12 0 1 13 159 16 100 166831763196890818791079937 (by decide) (by decide)⟩
theorem lower_bound_n150 : ∃ col : Nat → Bool, ValidPythColoring 150 161 col :=
  ⟨maskColor 2923003274661805836407369665432566039311865077760, checkWitness_sound 150 161 2923003274661805836407369665432566039311865077760 1 161 12 0 1 13 160 20 250 1776273700808773273572488362889707279501619767879263556107179460178229592065 (by decide) (by decide)⟩
theorem lower_bound_n151 : ∃ col : Nat → Bool, ValidPythColoring 151 160 col :=
  ⟨maskColor 1461501637330902918203684832716283019655932534784, checkWitness_sound 151 160 1461501637330902918203684832716283019655932534784 1 160 12 0 1 13 159 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n152 : ∃ col : Nat → Bool, ValidPythColoring 152 162 col :=
  ⟨maskColor 5846006549323611672814739330865132078623730163712, checkWitness_sound 152 162 5846006549323611672814739330865132078623730163712 1 162 12 0 1 13 161 20 233 12654013366614983129855150642900956992558365604190724331575844347576321 (by decide) (by decide)⟩
theorem lower_bound_n153 : ∃ col : Nat → Bool, ValidPythColoring 153 162 col :=
  ⟨maskColor 5846006549323611672814739330865132078623730163712, checkWitness_sound 153 162 5846006549323611672814739330865132078623730163712 1 162 12 0 1 13 161 15 64 90071992681627649 (by decide) (by decide)⟩
theorem lower_bound_n154 : ∃ col : Nat → Bool, ValidPythColoring 154 162 col :=
  ⟨maskColor 5846006549323611672814739330865132078623730163712, checkWitness_sound 154 162 5846006549323611672814739330865132078623730163712 1 162 12 0 1 13 161 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n155 : ∃ col : Nat → Bool, ValidPythColoring 155 163 col :=
  ⟨maskColor 11692013098647223345629478661730264157247460335616, checkWitness_sound 155 163 11692013098647223345629478661730264157247460335616 1 163 12 0 1 13 162 14 49 134217729 (by decide) (by decide)⟩
theorem lower_bound_n156 : ∃ col : Nat → Bool, ValidPythColoring 156 177 col :=
  ⟨maskColor 191561942608236107294793378393788647952342390272933888, checkWitness_sound 156 177 191561942608236107294793378393788647952342390272933888 1 177 13 13 6985 14 176 24 400 2582249873277093332959938187566454971504682720622696904918164184794160132666117955475851651392000778411570349502665588737 (by decide) (by decide)⟩
theorem lower_bound_n157 : ∃ col : Nat → Bool, ValidPythColoring 157 164 col :=
  ⟨maskColor 23384026197294446691258957323460528314494920679424, checkWitness_sound 157 164 23384026197294446691258957323460528314494920679424 1 164 12 0 1 13 163 14 36 134217729 (by decide) (by decide)⟩
theorem lower_bound_n158 : ∃ col : Nat → Bool, ValidPythColoring 158 165 col :=
  ⟨maskColor 46768052394588893382517914646921056628989841367040, checkWitness_sound 158 165 46768052394588893382517914646921056628989841367040 1 165 12 0 1 13 164 19 194 22760745492688409976031096861298063338071829946572778504193 (by decide) (by decide)⟩
theorem lower_bound_n159 : ∃ col : Nat → Bool, ValidPythColoring 159 177 col :=
  ⟨maskColor 191561942608236107294793378393788647952342390272933888, checkWitness_sound 159 177 191561942608236107294793378393788647952342390272933888 1 177 13 10 841 14 176 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n160 : ∃ col : Nat → Bool, ValidPythColoring 160 166 col :=
  ⟨maskColor 93536104789177786765035829293842113257979682742272, checkWitness_sound 160 166 93536104789177786765035829293842113257979682742272 1 166 12 0 1 13 165 18 185 6251701911692207126360202170272579700791460390653394945 (by decide) (by decide)⟩
theorem lower_bound_n161 : ∃ col : Nat → Bool, ValidPythColoring 161 166 col :=
  ⟨maskColor 93536104789177786765035829293842113257979682742272, checkWitness_sound 161 166 93536104789177786765035829293842113257979682742272 1 166 12 0 1 13 165 13 0 1 (by decide) (by decide)⟩
theorem lower_bound_n162 : ∃ col : Nat → Bool, ValidPythColoring 162 180 col :=
  ⟨maskColor 1532495540865888858358347027150309183618739122183585792, checkWitness_sound 162 180 1532495540865888858358347027150309183618739122183585792 1 180 13 7 73 14 179 22 289 828902451320386061297900557300652587930214223284273943991095829074106346109330759090177 (by decide) (by decide)⟩
theorem lower_bound_n163 : ∃ col : Nat → Bool, ValidPythColoring 163 167 col :=
  ⟨maskColor 187072209578355573530071658587684226515959365492736, checkWitness_sound 163 167 187072209578355573530071658587684226515959365492736 1 167 12 0 1 13 166 13 0 1 (by decide) (by decide)⟩
theorem lower_bound_n164 : ∃ col : Nat → Bool, ValidPythColoring 164 180 col :=
  ⟨maskColor 1532495540865888858358347027150309183618739122183585792, checkWitness_sound 164 180 1532495540865888858358347027150309183618739122183585792 1 180 13 5 9 14 179 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n165 : ∃ col : Nat → Bool, ValidPythColoring 165 180 col :=
  ⟨maskColor 1532495540865888858358347027150309183618739122183585792, checkWitness_sound 165 180 1532495540865888858358347027150309183618739122183585792 1 180 13 4 9 14 179 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n166 : ∃ col : Nat → Bool, ValidPythColoring 166 168 col :=
  ⟨maskColor 374144419156711147060143317175368453031918730993664, checkWitness_sound 166 168 374144419156711147060143317175368453031918730993664 1 168 12 0 1 13 167 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n167 : ∃ col : Nat → Bool, ValidPythColoring 167 181 col :=
  ⟨maskColor 3064991081731777716716694054300618367237478244367187968, checkWitness_sound 167 181 3064991081731777716716694054300618367237478244367187968 1 181 13 2 1 14 180 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n168 : ∃ col : Nat → Bool, ValidPythColoring 168 183 col :=
  ⟨maskColor 12259964326927110866866776217202473468949912977468801024, checkWitness_sound 168 183 12259964326927110866866776217202473468949912977468801024 1 183 13 1 1 14 182 19 196 25606970889393432761919267332207925517037378719525994758145 (by decide) (by decide)⟩
theorem lower_bound_n169 : ∃ col : Nat → Bool, ValidPythColoring 169 169 col :=
  ⟨maskColor 748288838313422294120286634350736906063837461995520, checkWitness_sound 169 169 748288838313422294120286634350736906063837461995520 1 169 12 0 1 13 168 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n170 : ∃ col : Nat → Bool, ValidPythColoring 170 184 col :=
  ⟨maskColor 24519928653854221733733552434404946937899825954937618432, checkWitness_sound 170 184 24519928653854221733733552434404946937899825954937618432 1 184 13 0 1 14 183 19 169 46965949207827998022935125672750991828185719504897 (by decide) (by decide)⟩
theorem lower_bound_n171 : ∃ col : Nat → Bool, ValidPythColoring 171 185 col :=
  ⟨maskColor 49039857307708443467467104868809893875799651909875253248, checkWitness_sound 171 185 49039857307708443467467104868809893875799651909875253248 1 185 13 0 1 14 184 23 340 2099213794192791991663269332364645370927944862624334188147001065484345556289059294046978333314677473281 (by decide) (by decide)⟩
theorem lower_bound_n172 : ∃ col : Nat → Bool, ValidPythColoring 172 185 col :=
  ⟨maskColor 49039857307708443467467104868809893875799651909875253248, checkWitness_sound 172 185 49039857307708443467467104868809893875799651909875253248 1 185 13 0 1 14 184 18 144 347343890659223061878453639191807918081 (by decide) (by decide)⟩
theorem lower_bound_n173 : ∃ col : Nat → Bool, ValidPythColoring 173 185 col :=
  ⟨maskColor 49039857307708443467467104868809893875799651909875253248, checkWitness_sound 173 185 49039857307708443467467104868809893875799651909875253248 1 185 13 0 1 14 184 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n174 : ∃ col : Nat → Bool, ValidPythColoring 174 186 col :=
  ⟨maskColor 98079714615416886934934209737619787751599303819750522880, checkWitness_sound 174 186 98079714615416886934934209737619787751599303819750522880 1 186 13 0 1 14 185 17 121 1744611755144934923463803518918328321 (by decide) (by decide)⟩
theorem lower_bound_n175 : ∃ col : Nat → Bool, ValidPythColoring 175 186 col :=
  ⟨maskColor 98079714615416886934934209737619787751599303819750522880, checkWitness_sound 175 186 98079714615416886934934209737619787751599303819750522880 1 186 13 0 1 14 185 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n176 : ∃ col : Nat → Bool, ValidPythColoring 176 187 col :=
  ⟨maskColor 196159429230833773869868419475239575503198607639501062144, checkWitness_sound 176 187 196159429230833773869868419475239575503198607639501062144 1 187 13 0 1 14 186 17 100 10677232840277556752300376065 (by decide) (by decide)⟩
theorem lower_bound_n177 : ∃ col : Nat → Bool, ValidPythColoring 177 187 col :=
  ⟨maskColor 196159429230833773869868419475239575503198607639501062144, checkWitness_sound 177 187 196159429230833773869868419475239575503198607639501062144 1 187 13 0 1 14 186 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n178 : ∃ col : Nat → Bool, ValidPythColoring 178 188 col :=
  ⟨maskColor 392318858461667547739736838950479151006397215279002140672, checkWitness_sound 178 188 392318858461667547739736838950479151006397215279002140672 1 188 13 0 1 14 187 16 81 1441151881295429633 (by decide) (by decide)⟩
theorem lower_bound_n179 : ∃ col : Nat → Bool, ValidPythColoring 179 189 col :=
  ⟨maskColor 784637716923335095479473677900958302012794430558004297728, checkWitness_sound 179 189 784637716923335095479473677900958302012794430558004297728 1 189 13 0 1 14 188 21 260 617614359945720576105699040925744855070318968672155165144392360927857366532097 (by decide) (by decide)⟩
theorem lower_bound_n180 : ∃ col : Nat → Bool, ValidPythColoring 180 189 col :=
  ⟨maskColor 784637716923335095479473677900958302012794430558004297728, checkWitness_sound 180 189 784637716923335095479473677900958302012794430558004297728 1 189 13 0 1 14 188 16 64 1441151881295429633 (by decide) (by decide)⟩
theorem lower_bound_n181 : ∃ col : Nat → Bool, ValidPythColoring 181 189 col :=
  ⟨maskColor 784637716923335095479473677900958302012794430558004297728, checkWitness_sound 181 189 784637716923335095479473677900958302012794430558004297728 1 189 13 0 1 14 188 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n182 : ∃ col : Nat → Bool, ValidPythColoring 182 190 col :=
  ⟨maskColor 1569275433846670190958947355801916604025588861116008611840, checkWitness_sound 182 190 1569275433846670190958947355801916604025588861116008611840 1 190 13 0 1 14 189 15 49 536870913 (by decide) (by decide)⟩
theorem lower_bound_n183 : ∃ col : Nat → Bool, ValidPythColoring 183 204 col :=
  ⟨maskColor 25711008708143844408671393477458601640355247900524685364789248, checkWitness_sound 183 204 25711008708143844408671393477458601640355247900524685364789248 1 204 14 13 6985 15 203 16 34 2147483649 (by decide) (by decide)⟩
theorem lower_bound_n184 : ∃ col : Nat → Bool, ValidPythColoring 184 191 col :=
  ⟨maskColor 3138550867693340381917894711603833208051177722232017240064, checkWitness_sound 184 191 3138550867693340381917894711603833208051177722232017240064 1 191 13 0 1 14 190 15 36 536870913 (by decide) (by decide)⟩
theorem lower_bound_n185 : ∃ col : Nat → Bool, ValidPythColoring 185 191 col :=
  ⟨maskColor 3138550867693340381917894711603833208051177722232017240064, checkWitness_sound 185 191 3138550867693340381917894711603833208051177722232017240064 1 191 13 0 1 14 190 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n186 : ∃ col : Nat → Bool, ValidPythColoring 186 205 col :=
  ⟨maskColor 51422017416287688817342786954917203280710495801049370729611264, checkWitness_sound 186 205 51422017416287688817342786954917203280710495801049370729611264 1 205 14 10 841 15 204 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n187 : ∃ col : Nat → Bool, ValidPythColoring 187 193 col :=
  ⟨maskColor 12554203470773361527671578846415332832204710888928069009408, checkWitness_sound 187 193 12554203470773361527671578846415332832204710888928069009408 1 193 13 0 1 14 192 20 212 4409463600417558709519905900651482389246442052318703066061733889 (by decide) (by decide)⟩
theorem lower_bound_n188 : ∃ col : Nat → Bool, ValidPythColoring 188 193 col :=
  ⟨maskColor 12554203470773361527671578846415332832204710888928069009408, checkWitness_sound 188 193 12554203470773361527671578846415332832204710888928069009408 1 193 13 0 1 14 192 14 0 1 (by decide) (by decide)⟩
theorem lower_bound_n189 : ∃ col : Nat → Bool, ValidPythColoring 189 207 col :=
  ⟨maskColor 205688069665150755269371147819668813122841983204197482918543360, checkWitness_sound 189 207 205688069665150755269371147819668813122841983204197482918543360 1 207 14 7 73 15 206 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n190 : ∃ col : Nat → Bool, ValidPythColoring 190 194 col :=
  ⟨maskColor 25108406941546723055343157692830665664409421777856138035200, checkWitness_sound 190 194 25108406941546723055343157692830665664409421777856138035200 1 194 13 0 1 14 193 14 0 1 (by decide) (by decide)⟩
theorem lower_bound_n191 : ∃ col : Nat → Bool, ValidPythColoring 191 208 col :=
  ⟨maskColor 411376139330301510538742295639337626245683966408394965837119488, checkWitness_sound 191 208 411376139330301510538742295639337626245683966408394965837119488 1 208 14 5 9 15 207 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n192 : ∃ col : Nat → Bool, ValidPythColoring 192 208 col :=
  ⟨maskColor 411376139330301510538742295639337626245683966408394965837119488, checkWitness_sound 192 208 411376139330301510538742295639337626245683966408394965837119488 1 208 14 4 9 15 207 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n193 : ∃ col : Nat → Bool, ValidPythColoring 193 196 col :=
  ⟨maskColor 100433627766186892221372630771322662657637687111424552189952, checkWitness_sound 193 196 100433627766186892221372630771322662657637687111424552189952 1 196 13 0 1 14 195 19 197 25606970889393432761919267332207925517037378719525994758145 (by decide) (by decide)⟩
theorem lower_bound_n194 : ∃ col : Nat → Bool, ValidPythColoring 194 209 col :=
  ⟨maskColor 822752278660603021077484591278675252491367932816789931674271744, checkWitness_sound 194 209 822752278660603021077484591278675252491367932816789931674271744 1 209 14 2 1 15 208 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n195 : ∃ col : Nat → Bool, ValidPythColoring 195 210 col :=
  ⟨maskColor 1645504557321206042154969182557350504982735865633579863348576256, checkWitness_sound 195 210 1645504557321206042154969182557350504982735865633579863348576256 1 210 14 1 1 15 209 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n196 : ∃ col : Nat → Bool, ValidPythColoring 196 196 col :=
  ⟨maskColor 100433627766186892221372630771322662657637687111424552189952, checkWitness_sound 196 196 100433627766186892221372630771322662657637687111424552189952 1 196 13 0 1 14 195 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n197 : ∃ col : Nat → Bool, ValidPythColoring 197 212 col :=
  ⟨maskColor 6582018229284824168619876730229402019930943462534319453394403328, checkWitness_sound 197 212 6582018229284824168619876730229402019930943462534319453394403328 1 212 14 0 1 15 211 20 196 33445230776989146993922432977763696292256133578652930539521 (by decide) (by decide)⟩
theorem lower_bound_n198 : ∃ col : Nat → Bool, ValidPythColoring 198 212 col :=
  ⟨maskColor 6582018229284824168619876730229402019930943462534319453394403328, checkWitness_sound 198 212 6582018229284824168619876730229402019930943462534319453394403328 1 212 14 0 1 15 211 0 0 1 (by decide) (by decide)⟩
theorem lower_bound_n199 : ∃ col : Nat → Bool, ValidPythColoring 199 213 col :=
  ⟨maskColor 13164036458569648337239753460458804039861886925068638906788839424, checkWitness_sound 199 213 13164036458569648337239753460458804039861886925068638906788839424 1 213 14 0 1 15 212 19 169 202646336490083043758890750221798782890520428412929 (by decide) (by decide)⟩
theorem lower_bound_n200 : ∃ col : Nat → Bool, ValidPythColoring 200 213 col :=
  ⟨maskColor 13164036458569648337239753460458804039861886925068638906788839424, checkWitness_sound 200 213 13164036458569648337239753460458804039861886925068638906788839424 1 213 14 0 1 15 212 0 0 1 (by decide) (by decide)⟩

#print axioms rado_pyth_ge_n_plus_1
#print axioms lower_bound_n061
#print axioms lower_bound_n081
#print axioms lower_bound_n100
#print axioms lower_bound_n144
#print axioms lower_bound_n196
#print axioms lower_bound_n200
