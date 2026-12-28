import RadoA250026Core

/-!
# Universal Theorems for OEIS A250026 ($R_2(x_1^2 + \dots + x_n^2 = z^2)$)

Author: Rodrigue Roland (Haute École de la Province de Liège, ORCID 0009-0007-1319-7083)
Pure Lean 4.36.0 kernel proofs: zero Mathlib, zero `sorry`, zero `native_decide`,
standard axioms only.

Main results proved unconditionally in this file:
1. `rado_pyth_exact_square`: For EVERY integer `k ≥ 8`, `A250026(k^2) = k^2 + 1`
   (both the lower bound coloring on `{1..k^2}` and the impossibility of any valid
   2-coloring on `{1..k^2 + 1}`).
2. `rado_pyth_frobenius_lower` and `rado_pyth_frobenius_sqrt_lower`:
   For EVERY non-square integer `n ≥ 2`, letting `m0 = Nat.sqrt (n - 1) + 1`,
   `r = m0^2 - n`, and `m(n) = m0 + 1` if `r ∈ {1, 2, 4, 5, 7, 10, 13}` (the 7 gaps
   of the numerical semigroup ⟨3, 8⟩ with Frobenius number 13) else `m0`,
   `A250026(n) ≥ z_2(n, m(n)) ≥ ⌈m(n)√n⌉ + 1`.
-/

-- ============================================================================
-- SECTION 1: BASIC COLORING & MULTIPLICITY COMBINATORS
-- ============================================================================

theorem valid_flip {n N : Nat} {col : Nat → Bool} (h : ValidPythColoring n N col) :
    ValidPythColoring n N (fun x => !col x) := by
  refine ⟨?_, ?_⟩
  · intro xs z hlen hxs hz1 hzN hzc heq
    apply h.2 xs z hlen
    · intro x hx
      have ⟨h1, h2, h3⟩ := hxs x hx
      exact ⟨h1, h2, by cases hc : col x <;> simp [hc] at h3 ⊢⟩
    · exact hz1
    · exact hzN
    · cases hc : col z <;> simp [hc] at hzc ⊢
    · exact heq
  · intro xs z hlen hxs hz1 hzN hzc heq
    apply h.1 xs z hlen
    · intro x hx
      have ⟨h1, h2, h3⟩ := hxs x hx
      exact ⟨h1, h2, by cases hc : col x <;> simp [hc] at h3 ⊢⟩
    · exact hz1
    · exact hzN
    · cases hc : col z <;> simp [hc] at hzc ⊢
    · exact heq

theorem sumSq_append (xs ys : List Nat) : sumSq (xs ++ ys) = sumSq xs + sumSq ys := by
  induction xs with
  | nil => simp [sumSq]
  | cons a tl ih => simp [sumSq, ih, Nat.add_assoc]

theorem sumSq_replicate (m x : Nat) : sumSq (List.replicate m x) = m * (x * x) := by
  induction m with
  | zero => simp [sumSq]
  | succ k ih =>
    simp only [List.replicate_succ, sumSq, ih, Nat.succ_mul]
    omega

/-- Build a list from `(value, multiplicity)` pairs. -/
def expandTerms : List (Nat × Nat) → List Nat
  | [] => []
  | (u, m) :: rest => List.replicate m u ++ expandTerms rest

def sumMult : List (Nat × Nat) → Nat
  | [] => 0
  | (_, m) :: rest => m + sumMult rest

def sumTermSq : List (Nat × Nat) → Nat
  | [] => 0
  | (u, m) :: rest => m * (u * u) + sumTermSq rest

theorem expandTerms_length (ts : List (Nat × Nat)) : (expandTerms ts).length = sumMult ts := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, m⟩
    simp [expandTerms, sumMult, List.length_append, List.length_replicate, ih]

theorem expandTerms_sumSq (ts : List (Nat × Nat)) : sumSq (expandTerms ts) = sumTermSq ts := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, m⟩
    simp [expandTerms, sumTermSq, sumSq_append, sumSq_replicate, ih]

theorem expandTerms_mem {ts : List (Nat × Nat)} {x : Nat} (hx : x ∈ expandTerms ts) :
    ∃ m, (x, m) ∈ ts := by
  induction ts with
  | nil => simp [expandTerms] at hx
  | cons p rest ih =>
    rcases p with ⟨u, m⟩
    simp only [expandTerms, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hrest
    · exact ⟨m, List.mem_cons_self ..⟩
    · obtain ⟨m', hm'⟩ := ih hrest
      exact ⟨m', List.mem_cons_of_mem _ hm'⟩

/-- Core forcing lemma: if all LHS terms in `ts` have color `c` and lie in `[1, N]`,
    with total multiplicity `n` and sum of squares `z^2` (`1 ≤ z ≤ N`), then `col z = !c`. -/
theorem force_from_terms {n N : Nat} {col : Nat → Bool} (hval : ValidPythColoring n N col)
    (c : Bool) (ts : List (Nat × Nat)) (z : Nat)
    (hlen : sumMult ts = n)
    (hsq : sumTermSq ts = z * z)
    (hz1 : 1 ≤ z) (hzN : z ≤ N)
    (hts : ∀ u m, (u, m) ∈ ts → 1 ≤ u ∧ u ≤ N ∧ col u = c) :
    col z = !c := by
  by_cases hzc : col z = c
  · exfalso
    have hno : NoMonoPyth n N col c := by cases c with | false => exact hval.1 | true => exact hval.2
    apply hno (expandTerms ts) z
    · rw [expandTerms_length, hlen]
    · intro x hx
      obtain ⟨m, hm⟩ := expandTerms_mem hx
      exact hts x m hm
    · exact hz1
    · exact hzN
    · exact hzc
    · rw [expandTerms_sumSq, hsq]
  · cases hcz : col z <;> cases c <;> simp_all

/-- Contradiction version when `col z` is ALREADY known to equal `c`. -/
theorem contra_from_terms {n N : Nat} {col : Nat → Bool} (hval : ValidPythColoring n N col)
    (c : Bool) (ts : List (Nat × Nat)) (z : Nat)
    (hlen : sumMult ts = n)
    (hsq : sumTermSq ts = z * z)
    (hz1 : 1 ≤ z) (hzN : z ≤ N) (hzc : col z = c)
    (hts : ∀ u m, (u, m) ∈ ts → 1 ≤ u ∧ u ≤ N ∧ col u = c) :
    False := by
  have hne := force_from_terms hval c ts z hlen hsq hz1 hzN hts
  rw [hzc] at hne
  cases c <;> simp at hne

-- ============================================================================
-- SECTION 2: FROBENIUS COIN-DECOMPOSITION LEMMAS (PURE `omega`, ZERO CASES!)
-- ============================================================================

theorem frob_3_8 (t : Nat) (ht : 21 ≤ t) :
    ∃ x y, 3 * x + 8 * y = t ∧ x ≤ 7 ∧ 8 * (x + y) ≤ t + 35 := by
  refine ⟨(3 * t) % 8, (t - 3 * ((3 * t) % 8)) / 8, ?_, ?_, ?_⟩ <;> omega

theorem frob_5_8 (t : Nat) (ht : 35 ≤ t) :
    ∃ x y, 5 * x + 8 * y = t ∧ x ≤ 7 ∧ 8 * (x + y) ≤ t + 21 := by
  refine ⟨(5 * t) % 8, (t - 5 * ((5 * t) % 8)) / 8, ?_, ?_, ?_⟩ <;> omega

theorem frob_8_15 (t : Nat) (ht : 112 ≤ t) :
    ∃ x y, 8 * x + 15 * y = t ∧ x ≤ 14 ∧ 15 * (x + y) ≤ t + 98 := by
  refine ⟨(2 * t) % 15, (t - 8 * ((2 * t) % 15)) / 15, ?_, ?_, ?_⟩ <;> omega

theorem frob_3_35 (t : Nat) (ht : 102 ≤ t) :
    ∃ x y, 3 * x + 35 * y = t ∧ x ≤ 34 ∧ 35 * (x + y) ≤ t + 1088 := by
  refine ⟨(12 * t) % 35, (t - 3 * ((12 * t) % 35)) / 35, ?_, ?_, ?_⟩ <;> omega

theorem frob_3_80 (t : Nat) (ht : 237 ≤ t) :
    ∃ x y, 3 * x + 80 * y = t ∧ x ≤ 79 ∧ 80 * (x + y) ≤ t + 6083 := by
  refine ⟨(27 * t) % 80, (t - 3 * ((27 * t) % 80)) / 80, ?_, ?_, ?_⟩ <;> omega

theorem frob_8_35 (t : Nat) (ht : 272 ≤ t) :
    ∃ x y, 8 * x + 35 * y = t ∧ x ≤ 34 ∧ 35 * (x + y) ≤ t + 918 := by
  refine ⟨(22 * t) % 35, (t - 8 * ((22 * t) % 35)) / 35, ?_, ?_, ?_⟩ <;> omega

-- ============================================================================
-- SECTION 3: UNIVERSAL ALGEBRAIC UPPER BOUND FOR ALL SQUARES k >= 14
-- ============================================================================

private theorem mul_sq (c k : Nat) : (c * c) * (k * k) = (c * k) * (c * k) := by
  calc (c * c) * (k * k) = c * (c * (k * k)) := Nat.mul_assoc ..
    _ = c * ((c * k) * k) := by rw [Nat.mul_assoc]
    _ = c * (k * (c * k)) := by rw [Nat.mul_comm (c * k) k]
    _ = (c * k) * (c * k) := (Nat.mul_assoc ..).symm

private theorem mul_sq_r (c k : Nat) : (k * k) * (c * c) = (c * k) * (c * k) := by
  rw [Nat.mul_comm, mul_sq]

private theorem sq_ge_lin {k : Nat} (hk : 14 ≤ k) :
    196 ≤ k * k ∧ 14 * k ≤ k * k :=
  ⟨Nat.mul_le_mul hk hk, Nat.mul_le_mul_right k hk⟩

private theorem expand_even_blue (t : Nat) (ht : 2 ≤ t) :
    (2 * t * (2 * t) - (t - 2) - 1) * (2 * t * (2 * t)) +
      (t - 2) * ((2 * t + 2) * (2 * t + 2)) + 1 * ((2 * t + 3) * (2 * t + 3)) =
      (2 * t * (2 * t) + 1) * (2 * t * (2 * t) + 1) := by
  have h4t : 2 * t * (2 * t) = 4 * (t * t) := (mul_sq 2 t).symm
  have ht2 : 4 ≤ t * t := Nat.mul_le_mul ht ht
  have h1 : (t - 2) + 1 ≤ 4 * (t * t) := by
    have : t ≤ t * t := Nat.le_mul_self t
    omega
  rw [h4t]
  have hsub : (4 * (t * t) - (t - 2) - 1) * (4 * (t * t)) + ((t - 2) + 1) * (4 * (t * t)) =
      (4 * (t * t)) * (4 * (t * t)) := by
    rw [← Nat.add_mul]
    have : 4 * (t * t) - (t - 2) - 1 + (t - 2 + 1) = 4 * (t * t) := by omega
    rw [this]
  have hadd : ((t - 2) + 1) * (4 * (t * t)) = (t - 2) * (4 * (t * t)) + 4 * (t * t) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hkk1 : (4 * (t * t) + 1) * (4 * (t * t) + 1) =
      (4 * (t * t)) * (4 * (t * t)) + 8 * (t * t) + 1 := by
    simp [Nat.add_mul, Nat.mul_add]; omega
  have hp2 : (2 * t + 2) * (2 * t + 2) = 4 * (t * t) + 8 * t + 4 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h4t]; omega
  have hp3 : (2 * t + 3) * (2 * t + 3) = 4 * (t * t) + 12 * t + 9 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h4t]; omega
  have ht8 : (t - 2) * (8 * t) + 16 * t = 8 * (t * t) := by
    have h1 : (t - 2) * (8 * t) + 2 * (8 * t) = t * (8 * t) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ht]
    have h2 : t * (8 * t) = 8 * (t * t) := Nat.mul_left_comm t 8 t
    omega
  rw [hp2, hp3, hkk1, Nat.mul_add, Nat.mul_add]
  omega

private theorem expand_1mod4_blue (t : Nat) (ht : 2 ≤ t) :
    ((4 * t + 1) * (4 * t + 1) - (t - 2) - 2) * ((4 * t + 1) * (4 * t + 1)) +
      (t - 2) * ((4 * t + 5) * (4 * t + 5)) +
      1 * ((4 * t + 2) * (4 * t + 2)) + 1 * ((4 * t + 7) * (4 * t + 7)) =
      ((4 * t + 1) * (4 * t + 1) + 1) * ((4 * t + 1) * (4 * t + 1) + 1) := by
  have h16t : 4 * t * (4 * t) = 16 * (t * t) := (mul_sq 4 t).symm
  have hkk : (4 * t + 1) * (4 * t + 1) = 16 * (t * t) + 8 * t + 1 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h16t]; omega
  have ht2 : 4 ≤ t * t := Nat.mul_le_mul ht ht
  have htle : t ≤ t * t := Nat.le_mul_self t
  rw [hkk]
  have hsub : (16 * (t * t) + 8 * t + 1 - (t - 2) - 2) * (16 * (t * t) + 8 * t + 1) +
      ((t - 2) + 2) * (16 * (t * t) + 8 * t + 1) =
      (16 * (t * t) + 8 * t + 1) * (16 * (t * t) + 8 * t + 1) := by
    rw [← Nat.add_mul]
    have : 16 * (t * t) + 8 * t + 1 - (t - 2) - 2 + (t - 2 + 2) = 16 * (t * t) + 8 * t + 1 := by omega
    rw [this]
  have hadd : ((t - 2) + 2) * (16 * (t * t) + 8 * t + 1) =
      (t - 2) * (16 * (t * t) + 8 * t + 1) + 2 * (16 * (t * t) + 8 * t + 1) := Nat.add_mul ..
  have hkk1 : (16 * (t * t) + 8 * t + 1 + 1) * (16 * (t * t) + 8 * t + 1 + 1) =
      (16 * (t * t) + 8 * t + 1) * (16 * (t * t) + 8 * t + 1) + 2 * (16 * (t * t) + 8 * t + 1) + 1 := by
    simp [Nat.add_mul, Nat.mul_add]; omega
  have hp5 : (4 * t + 5) * (4 * t + 5) = (16 * (t * t) + 8 * t + 1) + 32 * t + 24 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h16t]; omega
  have hp2 : (4 * t + 2) * (4 * t + 2) = (16 * (t * t) + 8 * t + 1) + 8 * t + 3 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h16t]; omega
  have hp7 : (4 * t + 7) * (4 * t + 7) = (16 * (t * t) + 8 * t + 1) + 48 * t + 48 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h16t]; omega
  have ht32 : (t - 2) * (32 * t) + 64 * t = 32 * (t * t) := by
    have h1 : (t - 2) * (32 * t) + 2 * (32 * t) = t * (32 * t) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ht]
    have h2 : t * (32 * t) = 32 * (t * t) := Nat.mul_left_comm t 32 t
    omega
  have hm_mul : (t - 2) * ((16 * (t * t) + 8 * t + 1) + 32 * t + 24) =
      (t - 2) * (16 * (t * t) + 8 * t + 1) + (t - 2) * (32 * t) + (t - 2) * 24 := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [hp5, hp2, hp7, hkk1, hm_mul]
  omega

private theorem expand_3mod4_blue (t : Nat) (ht : 2 ≤ t) :
    ((4 * t + 3) * (4 * t + 3) - (t - 2) - 2) * ((4 * t + 3) * (4 * t + 3)) +
      (t - 2) * ((4 * t + 7) * (4 * t + 7)) +
      1 * ((4 * t + 6) * (4 * t + 6)) + 1 * ((4 * t + 9) * (4 * t + 9)) =
      ((4 * t + 3) * (4 * t + 3) + 1) * ((4 * t + 3) * (4 * t + 3) + 1) := by
  have h16t : 4 * t * (4 * t) = 16 * (t * t) := (mul_sq 4 t).symm
  have hkk : (4 * t + 3) * (4 * t + 3) = 16 * (t * t) + 24 * t + 9 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h16t]; omega
  have ht2 : 4 ≤ t * t := Nat.mul_le_mul ht ht
  have htle : t ≤ t * t := Nat.le_mul_self t
  rw [hkk]
  have hsub : (16 * (t * t) + 24 * t + 9 - (t - 2) - 2) * (16 * (t * t) + 24 * t + 9) +
      ((t - 2) + 2) * (16 * (t * t) + 24 * t + 9) =
      (16 * (t * t) + 24 * t + 9) * (16 * (t * t) + 24 * t + 9) := by
    rw [← Nat.add_mul]
    have : 16 * (t * t) + 24 * t + 9 - (t - 2) - 2 + (t - 2 + 2) = 16 * (t * t) + 24 * t + 9 := by omega
    rw [this]
  have hadd : ((t - 2) + 2) * (16 * (t * t) + 24 * t + 9) =
      (t - 2) * (16 * (t * t) + 24 * t + 9) + 2 * (16 * (t * t) + 24 * t + 9) := Nat.add_mul ..
  have hkk1 : (16 * (t * t) + 24 * t + 9 + 1) * (16 * (t * t) + 24 * t + 9 + 1) =
      (16 * (t * t) + 24 * t + 9) * (16 * (t * t) + 24 * t + 9) + 2 * (16 * (t * t) + 24 * t + 9) + 1 := by
    simp [Nat.add_mul, Nat.mul_add]; omega
  have hp7 : (4 * t + 7) * (4 * t + 7) = (16 * (t * t) + 24 * t + 9) + 32 * t + 40 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h16t]; omega
  have hp6 : (4 * t + 6) * (4 * t + 6) = (16 * (t * t) + 24 * t + 9) + 24 * t + 27 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h16t]; omega
  have hp9 : (4 * t + 9) * (4 * t + 9) = (16 * (t * t) + 24 * t + 9) + 48 * t + 72 := by
    simp [Nat.add_mul, Nat.mul_add]; rw [h16t]; omega
  have ht32 : (t - 2) * (32 * t) + 64 * t = 32 * (t * t) := by
    have h1 : (t - 2) * (32 * t) + 2 * (32 * t) = t * (32 * t) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel ht]
    have h2 : t * (32 * t) = 32 * (t * t) := Nat.mul_left_comm t 32 t
    omega
  have hm_mul : (t - 2) * ((16 * (t * t) + 24 * t + 9) + 32 * t + 40) =
      (t - 2) * (16 * (t * t) + 24 * t + 9) + (t - 2) * (32 * t) + (t - 2) * 40 := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [hp7, hp6, hp9, hkk1, hm_mul]
  omega

/-- Pure algebraic universal upper bound: for EVERY `k ≥ 14`, NO 2-coloring of `{1..k^2 + 1}`
    avoids monochromatic solutions to `x_1^2 + ... + x_{k^2}^2 = z^2`. -/
theorem no_valid_square_ge_14 (k : Nat) (hk : 14 ≤ k) :
    ∀ col : Nat → Bool, ¬ ValidPythColoring (k * k) (k * k + 1) col := by
  intro col hval
  -- WLOG assume col 1 = false (by color-flip symmetry)
  suffices hmain : ∀ col : Nat → Bool, ValidPythColoring (k * k) (k * k + 1) col → col 1 = false → False by
    cases h1 : col 1
    · exact hmain col hval h1
    · exact hmain (fun x => !col x) (valid_flip hval) (by simp [h1])
  intro col hval hc1
  have ⟨hkk196, h14k⟩ := sq_ge_lin hk
  -- Base forcings: col k = true, col (k*k) = false
  have hck : col k = true := by
    have := force_from_terms hval false [(1, k * k)] k
      (by simp [sumMult]) (by simp [sumTermSq]) (by omega) (by omega)
      (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, hc1⟩)
    simpa using this
  have hck2 : col (k * k) = false := by
    have := force_from_terms hval true [(k, k * k)] (k * k)
      (by simp [sumMult]) (by simp [sumTermSq]) (by omega) (by omega)
      (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, hck⟩)
    simpa using this
  -- Split on col 2
  cases hc2 : col 2 with
  | false =>
    -- ========================== BRANCH A: col 1 = false, col 2 = false ==========================
    cases hc3 : col 3 with
    | false =>
      -- CASE A1: 1, 2, 3, k^2 all false (Red)!
      -- Helper: any z with (k+1) <= z <= k+6 is forced true (Blue) via Frobenius(3, 8)
      have hforce_shift : ∀ r, 1 ≤ r → r ≤ 6 → col (k + r) = true := by
        intro r hr1 hr6
        have hkr_sq : (k + r) * (k + r) = k * k + 2 * (r * k) + r * r := by
          simp [Nat.add_mul, Nat.mul_add]; rw [Nat.mul_comm k r]; omega
        have hT : 21 ≤ (k + r) * (k + r) - k * k := by
          have : 1 * k ≤ r * k := Nat.mul_le_mul_right k hr1
          omega
        obtain ⟨x, y, hxy, hx7, hsum⟩ := frob_3_8 ((k + r) * (k + r) - k * k) hT
        have hrk_le : r * k ≤ 6 * k := Nat.mul_le_mul_right k hr6
        have hrr_le : r * r ≤ 36 := Nat.mul_le_mul hr6 hr6
        have hle_kk : x + y ≤ k * k := by omega
        have := force_from_terms hval false [(1, k * k - x - y), (2, x), (3, y)] (k + r)
          (by simp [sumMult]; omega)
          (by simp [sumTermSq]; omega)
          (by omega) (by omega)
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hc1⟩
              · exact ⟨by omega, by omega, hc2⟩
              · exact ⟨by omega, by omega, hc3⟩)
        simpa using this
      have hkp1 := hforce_shift 1 (by omega) (by omega)
      have hkp2 := hforce_shift 2 (by omega) (by omega)
      have hkp3 := hforce_shift 3 (by omega) (by omega)
      have hkp4 := hforce_shift 4 (by omega) (by omega)
      have hkp6 := hforce_shift 6 (by omega) (by omega)
      -- Force k^2 + 1 = true (Blue) via Red {1, 2, 3, k^2}
      have hck2p1 : col (k * k + 1) = true := by
        obtain ⟨x, y, hxy, hx7, hsum⟩ := frob_3_8 (k * k + 2) (by omega)
        have hle : x + y + 1 ≤ k * k := by omega
        have hsq_eq : (k * k - 1 - x - y) * 1 + x * 4 + y * 9 + 1 * ((k * k) * (k * k)) =
            (k * k + 1) * (k * k + 1) := by
          have : (k * k + 1) * (k * k + 1) = (k * k) * (k * k) + 2 * (k * k) + 1 := by
            simp [Nat.add_mul, Nat.mul_add]; omega
          omega
        have := force_from_terms hval false [(1, k * k - 1 - x - y), (2, x), (3, y), (k * k, 1)] (k * k + 1)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; omega)
          (by omega) (by omega)
          (by intro u m hm; simp at hm
              rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hc1⟩
              · exact ⟨by omega, by omega, hc2⟩
              · exact ⟨by omega, by omega, hc3⟩
              · exact ⟨by omega, by omega, hck2⟩)
        simpa using this
      -- Contradiction in Blue on k^2 + 1 according to k mod 4!
      have hmod : k % 2 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3 := by omega
      rcases hmod with hev | h1m4 | h3m4
      · -- k = 2*t
        have hkeq : k = 2 * (k / 2) := by omega
        have ht2 : 2 ≤ k / 2 := by omega
        have hsq := expand_even_blue (k / 2) ht2
        rw [← hkeq] at hsq
        exact contra_from_terms hval true
          [(k, k * k - (k / 2 - 2) - 1), (k + 2, k / 2 - 2), (k + 3, 1)] (k * k + 1)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; omega)
          (by omega) (by omega) hck2p1
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hck⟩
              · exact ⟨by omega, by omega, hkp2⟩
              · exact ⟨by omega, by omega, hkp3⟩)
      · -- k = 4*t + 1
        have hkeq : k = 4 * (k / 4) + 1 := by omega
        have ht2 : 2 ≤ k / 4 := by omega
        have hsq := expand_1mod4_blue (k / 4) ht2
        have h5 : 4 * (k / 4) + 5 = k + 4 := by omega
        have h2 : 4 * (k / 4) + 2 = k + 1 := by omega
        have h7 : 4 * (k / 4) + 7 = k + 6 := by omega
        rw [h5, h2, h7, ← hkeq] at hsq
        exact contra_from_terms hval true
          [(k, k * k - (k / 4 - 2) - 2), (k + 4, k / 4 - 2), (k + 1, 1), (k + 6, 1)] (k * k + 1)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; omega)
          (by omega) (by omega) hck2p1
          (by intro u m hm; simp at hm
              rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hck⟩
              · exact ⟨by omega, by omega, hkp4⟩
              · exact ⟨by omega, by omega, hkp1⟩
              · exact ⟨by omega, by omega, hkp6⟩)
      · -- k = 4*t + 3
        have hkeq : k = 4 * (k / 4) + 3 := by omega
        have ht2 : 2 ≤ k / 4 := by omega
        have hsq := expand_3mod4_blue (k / 4) ht2
        have h7 : 4 * (k / 4) + 7 = k + 4 := by omega
        have h6 : 4 * (k / 4) + 6 = k + 3 := by omega
        have h9 : 4 * (k / 4) + 9 = k + 6 := by omega
        rw [h7, h6, h9, ← hkeq] at hsq
        exact contra_from_terms hval true
          [(k, k * k - (k / 4 - 2) - 2), (k + 4, k / 4 - 2), (k + 3, 1), (k + 6, 1)] (k * k + 1)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; omega)
          (by omega) (by omega) hck2p1
          (by intro u m hm; simp at hm
              rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hck⟩
              · exact ⟨by omega, by omega, hkp4⟩
              · exact ⟨by omega, by omega, hkp3⟩
              · exact ⟨by omega, by omega, hkp6⟩)
    | true =>
      -- CASE A2: 1=R, 2=R, 3=B!
      -- Force 2k=B, 3k=R
      have hc2k : col (2 * k) = true := by
        have := force_from_terms hval false [(2, k * k)] (2 * k)
          (by simp [sumMult]) (by simp only [sumTermSq, Nat.add_zero]; exact mul_sq_r 2 k)
          (by omega) (by omega)
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, hc2⟩)
        simpa using this
      have hsq3k : k * k * (3 * 3) = (3 * k) * (3 * k) := mul_sq_r 3 k
      have hc3k : col (3 * k) = false := by
        have := force_from_terms hval true [(3, k * k)] (3 * k)
          (by simp [sumMult]) (by simp only [sumTermSq, Nat.add_zero]; exact hsq3k)
          (by omega) (by omega)
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, hc3⟩)
        simpa using this
      -- Force 6 = B (if 6=R, Red {1,2,6} forces 3k=B via frob_3_35!)
      have hc6 : col 6 = true := by
        cases h6 : col 6 with
        | true => rfl
        | false =>
          exfalso
          obtain ⟨x, y, hxy, hx34, hsum⟩ := frob_3_35 (8 * (k * k)) (by omega)
          have hle : x + y ≤ k * k := by omega
          exact contra_from_terms hval false [(1, k * k - x - y), (2, x), (6, y)] (3 * k)
            (by simp [sumMult]; omega)
            (by simp only [sumTermSq, Nat.add_zero]; rw [← hsq3k]; omega)
            (by omega) (by omega) hc3k
            (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨by omega, by omega, hc1⟩
                · exact ⟨by omega, by omega, hc2⟩
                · exact ⟨by omega, by omega, h6⟩)
      -- Force 9 = B (if 9=R, Red {1,2,9} forces 3k=B via frob_3_80!)
      have hc9 : col 9 = true := by
        cases h9 : col 9 with
        | true => rfl
        | false =>
          exfalso
          obtain ⟨x, y, hxy, hx79, hsum⟩ := frob_3_80 (8 * (k * k)) (by omega)
          have hle : x + y ≤ k * k := by omega
          exact contra_from_terms hval false [(1, k * k - x - y), (2, x), (9, y)] (3 * k)
            (by simp [sumMult]; omega)
            (by simp only [sumTermSq, Nat.add_zero]; rw [← hsq3k]; omega)
            (by omega) (by omega) hc3k
            (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨by omega, by omega, hc1⟩
                · exact ⟨by omega, by omega, hc2⟩
                · exact ⟨by omega, by omega, h9⟩)
      -- Force 9k = R (from 9 = B)
      have hsq9k : k * k * (9 * 9) = (9 * k) * (9 * k) := mul_sq_r 9 k
      have hc9k : col (9 * k) = false := by
        have := force_from_terms hval true [(9, k * k)] (9 * k)
          (by simp [sumMult]) (by simp only [sumTermSq, Nat.add_zero]; exact hsq9k)
          (by omega) (by omega)
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, hc9⟩)
        simpa using this
      -- Red {1, 2, 3k, 9k} forces 10k = B!
      have hsq10k : 100 * (k * k) = (10 * k) * (10 * k) := mul_sq 10 k
      have hc10k : col (10 * k) = true := by
        have := force_from_terms hval false [(1, k * k - 4), (2, 1), (3 * k, 2), (9 * k, 1)] (10 * k)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; rw [← hsq3k, ← hsq9k, ← hsq10k]; omega)
          (by omega) (by omega)
          (by intro u m hm; simp at hm
              rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hc1⟩
              · exact ⟨by omega, by omega, hc2⟩
              · exact ⟨by omega, by omega, hc3k⟩
              · exact ⟨by omega, by omega, hc9k⟩)
        simpa using this
      -- Blue {3, 6, 9, k, 2k} forces 10k = R => CONTRADICTION!!
      have hsq2k : 4 * (k * k) = (2 * k) * (2 * k) := mul_sq 2 k
      exact contra_from_terms hval true
        [(3, k * k - 30), (6, 3), (9, 2), (k, 3), (2 * k, 22)] (10 * k)
        (by simp [sumMult]; omega)
        (by simp only [sumTermSq, Nat.add_zero]; rw [← hsq2k, ← hsq10k]; omega)
        (by omega) (by omega) hc10k
        (by intro u m hm; simp at hm
            rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨by omega, by omega, hc3⟩
            · exact ⟨by omega, by omega, hc6⟩
            · exact ⟨by omega, by omega, hc9⟩
            · exact ⟨by omega, by omega, hck⟩
            · exact ⟨by omega, by omega, hc2k⟩)
  | true =>
    -- ========================== BRANCH B: col 1 = false, col 2 = true ==========================
    have hsq2k : k * k * (2 * 2) = (2 * k) * (2 * k) := mul_sq_r 2 k
    have hc2k : col (2 * k) = false := by
      have := force_from_terms hval true [(2, k * k)] (2 * k)
        (by simp [sumMult]) (by simp only [sumTermSq, Nat.add_zero]; exact hsq2k)
        (by omega) (by omega)
        (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, hc2⟩)
      simpa using this
    cases hc3 : col 3 with
    | true =>
      -- CASE B1: 1=R, 2k=R; 2=B, 3=B, k=B!
      -- Blue {2, 3} forces 2k+5 = R
      have hsq2k5 : (2 * k + 5) * (2 * k + 5) = 4 * (k * k) + 20 * k + 25 := by
        simp [Nat.add_mul, Nat.mul_add]
        have : 2 * k * (2 * k) = 4 * (k * k) := (mul_sq 2 k).symm
        omega
      have hc2k5 : col (2 * k + 5) = false := by
        have := force_from_terms hval true [(2, k * k - 4 * k - 5), (3, 4 * k + 5)] (2 * k + 5)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; rw [hsq2k5]; omega)
          (by omega) (by omega)
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hc2⟩
              · exact ⟨by omega, by omega, hc3⟩)
        simpa using this
      -- Red {1, 2k+5} forces 5k+12 = B!
      have hsq5k12 : (5 * k + 12) * (5 * k + 12) = 25 * (k * k) + 120 * k + 144 := by
        simp [Nat.add_mul, Nat.mul_add]
        have h25 : 5 * k * (5 * k) = 25 * (k * k) := (mul_sq 5 k).symm
        omega
      have hc5k12 : col (5 * k + 12) = true := by
        have := force_from_terms hval false [(1, k * k - 6), (2 * k + 5, 6)] (5 * k + 12)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; rw [hsq2k5, hsq5k12]; omega)
          (by omega) (by omega)
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hc1⟩
              · exact ⟨by omega, by omega, hc2k5⟩)
        simpa using this
      -- Split on col 4!
      cases hc4 : col 4 with
      | true =>
        -- B1a (4=B): Blue {2, 4, k} forces 5k+12 = R (10k+19 copies of 4^2 + 21 copies of k^2!)
        exact contra_from_terms hval true
          [(2, k * k - 10 * k - 40), (4, 10 * k + 19), (k, 21)] (5 * k + 12)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; rw [hsq5k12]; omega)
          (by omega) (by omega) hc5k12
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hc2⟩
              · exact ⟨by omega, by omega, hc4⟩
              · exact ⟨by omega, by omega, hck⟩)
      | false =>
        -- Split on col 5!
        cases hc5 : col 5 with
        | true =>
          -- B1b (5=B): Blue {2, 3, 5, k} forces 5k+12 = R!
          exact contra_from_terms hval true
            [(2, k * k - 8 * k - 41), (3, 3 * k + 12), (5, 5 * k + 8), (k, 21)] (5 * k + 12)
            (by simp [sumMult]; omega)
            (by simp only [sumTermSq, Nat.add_zero]; rw [hsq5k12]; omega)
            (by omega) (by omega) hc5k12
            (by intro u m hm; simp at hm
                rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨by omega, by omega, hc2⟩
                · exact ⟨by omega, by omega, hc3⟩
                · exact ⟨by omega, by omega, hc5⟩
                · exact ⟨by omega, by omega, hck⟩)
        | false =>
          -- B1c (4=R, 5=R): Red {1, 4, 5} forces 2k = B via frob_5_8!
          obtain ⟨x, y, hxy, hx7, hsum⟩ := frob_5_8 (k * k) (by omega)
          have hle : x + y ≤ k * k := by omega
          exact contra_from_terms hval false [(1, k * k - x - y), (4, x), (5, y)] (2 * k)
            (by simp [sumMult]; omega)
            (by simp only [sumTermSq, Nat.add_zero]; rw [← hsq2k]; omega)
            (by omega) (by omega) hc2k
            (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨by omega, by omega, hc1⟩
                · exact ⟨by omega, by omega, hc4⟩
                · exact ⟨by omega, by omega, hc5⟩)
    | false =>
      -- CASE B2: 1=R, 3=R, 2k=R; 2=B, k=B!
      have hsq3k : k * k * (3 * 3) = (3 * k) * (3 * k) := mul_sq_r 3 k
      have hc3k : col (3 * k) = true := by
        have := force_from_terms hval false [(3, k * k)] (3 * k)
          (by simp [sumMult]) (by simp only [sumTermSq, Nat.add_zero]; exact hsq3k)
          (by omega) (by omega)
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨by omega, by omega, hc3⟩)
        simpa using this
      cases hc4 : col 4 with
      | false =>
        -- B2a (4=R): Red {1, 3, 4} forces 2k = B via frob_8_15!
        obtain ⟨x, y, hxy, hx14, hsum⟩ := frob_8_15 (3 * (k * k)) (by omega)
        have hle : x + y ≤ k * k := by omega
        exact contra_from_terms hval false [(1, k * k - x - y), (3, x), (4, y)] (2 * k)
          (by simp [sumMult]; omega)
          (by simp only [sumTermSq, Nat.add_zero]; rw [← hsq2k]; omega)
          (by omega) (by omega) hc2k
          (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨by omega, by omega, hc1⟩
              · exact ⟨by omega, by omega, hc3⟩
              · exact ⟨by omega, by omega, hc4⟩)
      | true =>
        cases hc6 : col 6 with
        | false =>
          -- B2b (6=R): Red {1, 3, 6} forces 2k = B via frob_8_35!
          obtain ⟨x, y, hxy, hx34, hsum⟩ := frob_8_35 (3 * (k * k)) (by omega)
          have hle : x + y ≤ k * k := by omega
          exact contra_from_terms hval false [(1, k * k - x - y), (3, x), (6, y)] (2 * k)
            (by simp [sumMult]; omega)
            (by simp only [sumTermSq, Nat.add_zero]; rw [← hsq2k]; omega)
            (by omega) (by omega) hc2k
            (by intro u m hm; simp at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨by omega, by omega, hc1⟩
                · exact ⟨by omega, by omega, hc3⟩
                · exact ⟨by omega, by omega, hc6⟩)
        | true =>
          -- B2c (4=B, 6=B): Blue {2, 4, 6, k} forces 3k = R via 1*k^2 + frob_3_8(k^2+1)!
          obtain ⟨x, y, hxy, hx7, hsum⟩ := frob_3_8 (k * k + 1) (by omega)
          have hle : x + y + 1 ≤ k * k := by omega
          exact contra_from_terms hval true [(2, k * k - 1 - x - y), (4, x), (6, y), (k, 1)] (3 * k)
            (by simp [sumMult]; omega)
            (by simp only [sumTermSq, Nat.add_zero]; rw [← hsq3k]; omega)
            (by omega) (by omega) hc3k
            (by intro u m hm; simp at hm
                rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨by omega, by omega, hc2⟩
                · exact ⟨by omega, by omega, hc4⟩
                · exact ⟨by omega, by omega, hc6⟩
                · exact ⟨by omega, by omega, hck⟩)

-- ============================================================================
-- SECTION 4: KERNEL-VERIFIED RUP CHECKER FOR THE 6 BASE SQUARES k = 8..13
-- ============================================================================

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def evalLit (col : Nat → Bool) (l : Lit) : Bool := col l.1 == l.2
def evalClause (col : Nat → Bool) (cl : Clause) : Bool := cl.any (evalLit col)
def evalCnf (col : Nat → Bool) (cnf : List Clause) : Bool := cnf.all (evalClause col)

def negLit (l : Lit) : Lit := (l.1, !l.2)

def hasLit (a : List Lit) (l : Lit) : Bool :=
  a.any (fun x => x.1 == l.1 && x.2 == l.2)

theorem hasLit_true {col : Nat → Bool} {a : List Lit} {l : Lit}
    (ha : ∀ x ∈ a, evalLit col x = true) (h : hasLit a l = true) :
    evalLit col l = true := by
  unfold hasLit at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxe⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hxe
  have h1 := ha x hx
  rcases x with ⟨v1, b1⟩
  rcases l with ⟨v2, b2⟩
  simp only at hxe
  rcases hxe with ⟨rfl, rfl⟩
  exact h1

theorem evalLit_neg_false {col : Nat → Bool} {l : Lit}
    (h : evalLit col (negLit l) = true) : evalLit col l = false := by
  rcases l with ⟨v, b⟩
  simp only [evalLit, negLit, beq_iff_eq] at h ⊢
  cases hc : col v <;> cases b <;> simp_all

/-- Scan a clause under assignment `a`:
    - `none` means already satisfied or >= 2 unassigned literals
    - `some none` means CONFLICT (all literals falsified by `a`!)
    - `some (some l)` means UNIT (all other literals falsified, `l` is forced!) -/
def scanClause (a : List Lit) : Clause → Option (Option Lit)
  | [] => some none
  | l :: rest =>
    if hasLit a (negLit l) then scanClause a rest
    else if rest.all (fun x => hasLit a (negLit x)) then some (some l)
    else none

theorem scanClause_conflict {col : Nat → Bool} {a : List Lit} {cl : Clause}
    (ha : ∀ x ∈ a, evalLit col x = true)
    (h : scanClause a cl = some none) :
    evalClause col cl = false := by
  induction cl with
  | nil => rfl
  | cons l rest ih =>
    unfold scanClause at h
    split at h
    · rename_i hneg
      have hf : evalLit col l = false := evalLit_neg_false (hasLit_true ha hneg)
      have hr : evalClause col rest = false := ih h
      unfold evalClause at hr ⊢
      simp [hf, hr]
    · split at h <;> cases h

theorem scanClause_unit {col : Nat → Bool} {a : List Lit} {cl : Clause} {u : Lit}
    (ha : ∀ x ∈ a, evalLit col x = true)
    (hcl : evalClause col cl = true)
    (h : scanClause a cl = some (some u)) :
    evalLit col u = true := by
  induction cl with
  | nil => simp [scanClause] at h
  | cons l rest ih =>
    unfold scanClause at h
    simp only [evalClause, List.any_cons, Bool.or_eq_true] at hcl
    split at h
    · rename_i hneg
      have hf : evalLit col l = false := evalLit_neg_false (hasLit_true ha hneg)
      rcases hcl with hl | hrest
      · rw [hl] at hf; cases hf
      · exact ih hrest h
    · split at h
      · rename_i hall
        injection h with h'
        injection h' with hlu
        subst hlu
        rcases hcl with hl | hrest
        · exact hl
        · exfalso
          rw [List.any_eq_true] at hrest
          obtain ⟨x, hx, hxt⟩ := hrest
          rw [List.all_eq_true] at hall
          have hxf := evalLit_neg_false (hasLit_true ha (hall x hx))
          rw [hxt] at hxf; cases hxf
      · cases h

/-- One pass of unit propagation over `cnf`; returns `(conflict?, new_assump)`. -/
def upPass (cnf : List Clause) (a : List Lit) : Bool × List Lit :=
  cnf.foldl (fun (st : Bool × List Lit) cl =>
    if st.1 then st
    else match scanClause st.2 cl with
      | some none => (true, st.2)
      | some (some u) => if hasLit st.2 u then st else (false, u :: st.2)
      | none => st) (false, a)

theorem upPass_sound {col : Nat → Bool} {cnf : List Clause} {a : List Lit}
    (hcnf : evalCnf col cnf = true)
    (ha : ∀ x ∈ a, evalLit col x = true) :
    let res := upPass cnf a
    (res.1 = true → False) ∧ (∀ x ∈ res.2, evalLit col x = true) := by
  unfold upPass
  have hgen : ∀ (cs : List Clause) (st : Bool × List Lit),
      (∀ cl ∈ cs, evalClause col cl = true) →
      (st.1 = true → False) →
      (∀ x ∈ st.2, evalLit col x = true) →
      let res := cs.foldl (fun (st : Bool × List Lit) cl =>
        if st.1 then st
        else match scanClause st.2 cl with
          | some none => (true, st.2)
          | some (some u) => if hasLit st.2 u then st else (false, u :: st.2)
          | none => st) st
      (res.1 = true → False) ∧ (∀ x ∈ res.2, evalLit col x = true) := by
    intro cs
    induction cs with
    | nil => intro st _ h1 h2; exact ⟨h1, h2⟩
    | cons cl rest ih =>
      intro st hcs h1 h2
      simp only [List.foldl_cons]
      have hcl : evalClause col cl = true := hcs cl (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, evalClause col c = true := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      cases hb : st.1 with
      | true => exact False.elim (h1 hb)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hsc : scanClause st.2 cl with
        | none => exact ih st hrest (by simp [hb]) h2
        | some opt =>
          cases opt with
          | none =>
            exfalso
            have hf := scanClause_conflict h2 hsc
            rw [hcl] at hf; cases hf
          | some u =>
            have hu : evalLit col u = true := scanClause_unit h2 hcl hsc
            by_cases hhas : hasLit st.2 u = true
            · simp only [hhas, ↓reduceIte]
              exact ih st hrest (by simp [hb]) h2
            · simp only [hhas]
              apply ih (false, u :: st.2) hrest (by simp)
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact hu
              · exact h2 x hx'
  have hclauses : ∀ cl ∈ cnf, evalClause col cl = true := by
    intro cl hcl; unfold evalCnf at hcnf; rw [List.all_eq_true] at hcnf; exact hcnf cl hcl
  exact hgen cnf (false, a) hclauses (by simp) ha

def upLoop (fuel : Nat) (cnf : List Clause) (a : List Lit) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    let res := upPass cnf a
    if res.1 then true else upLoop f cnf res.2

theorem upLoop_sound {col : Nat → Bool} {fuel : Nat} {cnf : List Clause} {a : List Lit}
    (hcnf : evalCnf col cnf = true)
    (ha : ∀ x ∈ a, evalLit col x = true)
    (h : upLoop fuel cnf a = true) : False := by
  induction fuel generalizing a with
  | zero => simp [upLoop] at h
  | succ f ih =>
    unfold upLoop at h
    have ⟨h1, h2⟩ := upPass_sound hcnf ha
    cases hr : (upPass cnf a).1 with
    | true => exact h1 hr
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h2 h

def checkRupLemma (cnf : List Clause) (lem : Clause) : Bool :=
  upLoop 10 cnf (lem.map negLit)

theorem checkRupLemma_sound {col : Nat → Bool} {cnf : List Clause} {lem : Clause}
    (hcnf : evalCnf col cnf = true)
    (h : checkRupLemma cnf lem = true) :
    evalClause col lem = true := by
  cases hev : evalClause col lem with
  | true => rfl
  | false =>
    exfalso
    apply upLoop_sound hcnf _ h
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    have hlf : evalLit col l = false := by
      unfold evalClause at hev
      by_cases ht : evalLit col l = true
      · have : lem.any (evalLit col) = true := List.any_eq_true.mpr ⟨l, hl, ht⟩
        rw [this] at hev; cases hev
      · cases hlv : evalLit col l <;> simp_all
    rcases l with ⟨v, b⟩
    simp only [evalLit, negLit, beq_iff_eq] at hlf ⊢
    cases hcv : col v <;> cases b <;> simp_all

def checkRupProof (cnf : List Clause) : List Clause → Bool
  | [] => false
  | lem :: rest =>
    if !checkRupLemma cnf lem then false
    else if lem.isEmpty then true
    else checkRupProof (lem :: cnf) rest

theorem checkRupProof_sound {col : Nat → Bool} {cnf proof : List Clause}
    (h : checkRupProof cnf proof = true) : evalCnf col cnf = false := by
  cases hcnf : evalCnf col cnf with
  | false => rfl
  | true =>
    exfalso
    induction proof generalizing cnf with
    | nil => simp [checkRupProof] at h
    | cons lem rest ih =>
      unfold checkRupProof at h
      cases hchk : checkRupLemma cnf lem with
      | false => simp [hchk] at h
      | true =>
        simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hlem : evalClause col lem = true := checkRupLemma_sound hcnf hchk
        cases lem with
        | nil => simp [evalClause] at hlem
        | cons l ls =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
          have hcnf' : evalCnf col ((l :: ls) :: cnf) = true := by
            unfold evalCnf at hcnf ⊢
            simp only [List.all_cons, Bool.and_eq_true]
            exact ⟨hlem, hcnf⟩
          exact ih h hcnf'

/-- Verify a list of arithmetic equations `(ts, z)` and compile them into CNF clauses
    (with WLOG unit `[(1, false)]`). -/
def checkEqValid (n N : Nat) (eq : List (Nat × Nat) × Nat) : Bool :=
  let (ts, z) := eq
  decide (1 ≤ z) && decide (z ≤ N) &&
  decide (sumMult ts == n) &&
  decide (sumTermSq ts == z * z) &&
  ts.all (fun p => decide (1 ≤ p.1) && decide (p.1 ≤ N))

def eqToClauses (eq : List (Nat × Nat) × Nat) : List Clause :=
  let vs := eq.2 :: eq.1.map Prod.fst
  [vs.map (fun v => (v, true)), vs.map (fun v => (v, false))]

def eqsToCnf (eqs : List (List (Nat × Nat) × Nat)) : List Clause :=
  [(1, false)] :: eqs.flatMap eqToClauses

theorem eqToClauses_valid {n N : Nat} {col : Nat → Bool} (hval : ValidPythColoring n N col)
    {eq : List (Nat × Nat) × Nat} (hok : checkEqValid n N eq = true) :
    ∀ cl ∈ eqToClauses eq, evalClause col cl = true := by
  rcases eq with ⟨ts, z⟩
  unfold checkEqValid at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hz1, hzN⟩, hlen⟩, hsq⟩, hts⟩ := hok
  intro cl hcl
  unfold eqToClauses at hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · -- Positive clause: not all false
    by_cases hev : evalClause col ((z :: ts.map Prod.fst).map (fun v => (v, true))) = true
    · exact hev
    · exfalso
      have hall_f : ∀ v ∈ z :: ts.map Prod.fst, col v = false := by
        intro v hv
        cases hcv : col v with
        | false => rfl
        | true =>
          exfalso; apply hev
          unfold evalClause; rw [List.any_eq_true]
          exact ⟨(v, true), List.mem_map.mpr ⟨v, hv, rfl⟩, by simp [evalLit, hcv]⟩
      apply contra_from_terms hval false ts z hlen hsq hz1 hzN (hall_f z (List.mem_cons_self ..))
      intro u m hm
      have hb := hts (u, m) hm
      exact ⟨hb.1, hb.2, hall_f u (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(u, m), hm, rfl⟩))⟩
  · -- Negative clause: not all true
    by_cases hev : evalClause col ((z :: ts.map Prod.fst).map (fun v => (v, false))) = true
    · exact hev
    · exfalso
      have hall_t : ∀ v ∈ z :: ts.map Prod.fst, col v = true := by
        intro v hv
        cases hcv : col v with
        | true => rfl
        | false =>
          exfalso; apply hev
          unfold evalClause; rw [List.any_eq_true]
          exact ⟨(v, false), List.mem_map.mpr ⟨v, hv, rfl⟩, by simp [evalLit, hcv]⟩
      apply contra_from_terms hval true ts z hlen hsq hz1 hzN (hall_t z (List.mem_cons_self ..))
      intro u m hm
      have hb := hts (u, m) hm
      exact ⟨hb.1, hb.2, hall_t u (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(u, m), hm, rfl⟩))⟩

def checkUnsatCert (n N : Nat) (eqs : List (List (Nat × Nat) × Nat)) (proof : List Clause) : Bool :=
  eqs.all (checkEqValid n N) && checkRupProof (eqsToCnf eqs) proof

theorem checkUnsatCert_sound {n N : Nat} {eqs : List (List (Nat × Nat) × Nat)} {proof : List Clause}
    (h : checkUnsatCert n N eqs proof = true) :
    ∀ col : Nat → Bool, ¬ ValidPythColoring n N col := by
  unfold checkUnsatCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨heqs, hrup⟩ := h
  suffices hmain : ∀ col : Nat → Bool, ValidPythColoring n N col → col 1 = false → False by
    intro col hval
    cases h1 : col 1
    · exact hmain col hval h1
    · exact hmain (fun x => !col x) (valid_flip hval) (by simp [h1])
  intro col hval hc1
  have hcnf_true : evalCnf col (eqsToCnf eqs) = true := by
    unfold evalCnf eqsToCnf
    rw [List.all_eq_true]
    intro cl hcl
    simp only [List.mem_cons, List.mem_flatMap] at hcl
    rcases hcl with rfl | ⟨eq, heq_mem, hcl_eq⟩
    · simp [evalClause, evalLit, hc1]
    · exact eqToClauses_valid hval (heqs eq heq_mem) cl hcl_eq
  have hcnf_false := checkRupProof_sound (col := col) hrup
  rw [hcnf_true] at hcnf_false
  cases hcnf_false

private def baseEqs_08 : List (List (Nat × Nat) × Nat) := [
  ([(1, 60), (2, 1), (4, 1), (7, 1), (64, 1)], 65),
  ([(1, 52), (2, 12)], 10),
  ([(1, 45), (2, 19)], 11),
  ([(1, 40), (3, 24)], 16),
  ([(1, 56), (5, 8)], 16),
  ([(1, 60), (7, 4)], 16),
  ([(1, 64)], 8),
  ([(1, 46), (15, 18)], 64),
  ([(1, 57), (16, 7)], 43),
  ([(2, 29), (4, 35)], 26),
  ([(2, 40), (6, 24)], 32),
  ([(2, 64)], 16),
  ([(2, 63), (62, 1)], 64),
  ([(3, 19), (5, 45)], 36),
  ([(3, 56), (15, 8)], 48),
  ([(4, 39), (7, 25)], 43),
  ([(4, 64)], 32),
  ([(4, 63), (36, 1)], 48),
  ([(6, 57), (16, 7)], 62),
  ([(7, 60), (8, 2), (10, 1), (26, 1)], 62),
  ([(8, 61), (10, 2), (11, 1)], 65),
  ([(8, 64)], 64)
]
private def baseRup_08 : List Clause := [
  [(2, true), (4, true), (7, true), (65, true), (64, true)],
  [(2, true), (10, true)],
  [(2, true), (11, true)],
  [(16, true), (3, true)],
  [(16, true), (5, true)],
  [(16, true), (7, true)],
  [(8, true)],
  [(15, true), (64, true)],
  [(16, true), (43, true)],
  [(62, false), (26, false), (10, false), (7, false)],
  [(11, false), (65, false), (10, false)],
  [(64, false)],
  [(15, true)],
  [(16, true)],
  [(2, false)],
  [(10, true)],
  [(11, true)],
  [(62, true)],
  [(65, false)],
  [(6, false)],
  [(32, true)],
  [(4, false)],
  [(7, true)],
  [(26, true)],
  []
]
set_option maxRecDepth 20000 in
private theorem no_valid_square_08 : ∀ col : Nat → Bool, ¬ ValidPythColoring 64 65 col :=
  checkUnsatCert_sound (eqs := baseEqs_08) (proof := baseRup_08) (by decide)

private def baseEqs_09 : List (List (Nat × Nat) × Nat) := [
  ([(1, 33), (2, 48)], 15),
  ([(1, 78), (6, 1), (7, 1), (81, 1)], 82),
  ([(1, 14), (7, 3), (10, 64)], 81),
  ([(1, 60), (7, 21)], 33),
  ([(1, 81)], 9),
  ([(1, 27), (11, 54)], 81),
  ([(1, 67), (21, 14)], 79),
  ([(2, 80), (11, 1)], 21),
  ([(2, 80), (79, 1)], 81),
  ([(6, 72), (21, 9)], 81),
  ([(6, 80), (33, 1)], 63),
  ([(7, 10), (9, 71)], 79),
  ([(7, 81)], 63),
  ([(9, 79), (10, 1), (15, 1)], 82),
  ([(9, 81)], 81)
]
private def baseRup_09 : List Clause := [
  [(2, true), (15, true)],
  [(82, true), (6, true), (7, true), (81, true)],
  [(10, true), (7, true), (81, true)],
  [(33, true), (7, true)],
  [(9, true)],
  [(11, true), (81, true)],
  [(21, true), (79, true)],
  [(7, false), (79, false)],
  [(82, false), (15, false), (10, false)],
  [(81, false)],
  [(11, true)],
  [(21, true)],
  [(2, false)],
  [(15, true)],
  [(79, true)],
  [(7, false)],
  [(10, true)],
  [(33, true)],
  [(63, true)],
  [(82, false)],
  [(6, false)],
  []
]
set_option maxRecDepth 20000 in
private theorem no_valid_square_09 : ∀ col : Nat → Bool, ¬ ValidPythColoring 81 82 col :=
  checkUnsatCert_sound (eqs := baseEqs_09) (proof := baseRup_09) (by decide)

private def baseEqs_10 : List (List (Nat × Nat) × Nat) := [
  ([(1, 93), (2, 7)], 11),
  ([(1, 77), (2, 23)], 13),
  ([(1, 68), (2, 32)], 14),
  ([(1, 96), (4, 1), (5, 1), (8, 1), (100, 1)], 101),
  ([(1, 50), (7, 50)], 50),
  ([(1, 100)], 10),
  ([(1, 89), (20, 11)], 67),
  ([(2, 96), (10, 4)], 28),
  ([(2, 100)], 20),
  ([(2, 99), (98, 1)], 100),
  ([(4, 95), (14, 5)], 50),
  ([(5, 49), (8, 51)], 67),
  ([(5, 26), (11, 74)], 98),
  ([(5, 80), (20, 20)], 100),
  ([(7, 68), (14, 32)], 98),
  ([(8, 11), (10, 89)], 98),
  ([(8, 55), (12, 45)], 100),
  ([(8, 95), (28, 5)], 100),
  ([(10, 96), (12, 3), (13, 1)], 101),
  ([(10, 100)], 100)
]
private def baseRup_10 : List Clause := [
  [(2, true), (11, true)],
  [(2, true), (13, true)],
  [(2, true), (14, true)],
  [(4, true), (101, true), (8, true), (5, true), (100, true)],
  [(7, true), (50, true)],
  [(10, true)],
  [(20, true), (67, true)],
  [(2, false), (28, false)],
  [(8, false), (98, false)],
  [(101, false), (12, false), (13, false)],
  [(100, false)],
  [(2, false)],
  [(11, true)],
  [(13, true)],
  [(14, true)],
  [(98, true)],
  [(7, false)],
  [(5, false)],
  [(8, false)],
  [(50, true)],
  [(20, true)],
  [(12, true)],
  [(28, true)],
  [(4, false)],
  [(101, false)],
  []
]
set_option maxRecDepth 20000 in
private theorem no_valid_square_10 : ∀ col : Nat → Bool, ¬ ValidPythColoring 100 101 col :=
  checkUnsatCert_sound (eqs := baseEqs_10) (proof := baseRup_10) (by decide)

private def baseEqs_11 : List (List (Nat × Nat) × Nat) := [
  ([(1, 105), (2, 16)], 13),
  ([(1, 96), (2, 25)], 14),
  ([(1, 65), (2, 56)], 17),
  ([(1, 117), (3, 1), (6, 1), (9, 1), (121, 1)], 122),
  ([(1, 95), (7, 26)], 37),
  ([(1, 30), (7, 91)], 67),
  ([(1, 121)], 11),
  ([(1, 68), (13, 53)], 95),
  ([(1, 88), (21, 33)], 121),
  ([(1, 110), (23, 11)], 77),
  ([(2, 120), (7, 1)], 23),
  ([(2, 48), (11, 73)], 95),
  ([(2, 88), (13, 33)], 77),
  ([(2, 120), (119, 1)], 121),
  ([(3, 120), (17, 1)], 37),
  ([(6, 120), (13, 1)], 67),
  ([(7, 100), (21, 21)], 119),
  ([(7, 121)], 77),
  ([(9, 12), (11, 109)], 119),
  ([(11, 119), (14, 1), (17, 1)], 122),
  ([(11, 121)], 121)
]
private def baseRup_11 : List Clause := [
  [(2, true), (13, true)],
  [(2, true), (14, true)],
  [(2, true), (17, true)],
  [(3, true), (122, true), (9, true), (6, true), (121, true)],
  [(37, true), (7, true)],
  [(67, true), (7, true)],
  [(11, true)],
  [(95, true), (13, true)],
  [(21, true), (121, true)],
  [(77, true), (23, true)],
  [(95, false), (2, false)],
  [(9, false), (119, false)],
  [(17, false), (122, false), (14, false)],
  [(121, false)],
  [(21, true)],
  [(13, false), (2, false)],
  [(2, false)],
  [(13, true)],
  [(14, true)],
  [(17, true)],
  [(119, true)],
  [(122, false)],
  [(7, false)],
  [(9, false)],
  [(37, true)],
  [(67, true)],
  [(77, true)],
  [(3, false)],
  [(6, false)],
  []
]
set_option maxRecDepth 20000 in
private theorem no_valid_square_11 : ∀ col : Nat → Bool, ¬ ValidPythColoring 121 122 col :=
  checkUnsatCert_sound (eqs := baseEqs_11) (proof := baseRup_11) (by decide)

private def baseEqs_12 : List (List (Nat × Nat) × Nat) := [
  ([(1, 140), (2, 1), (8, 1), (9, 1), (144, 1)], 145),
  ([(1, 117), (2, 27)], 15),
  ([(1, 90), (3, 54)], 24),
  ([(1, 126), (5, 18)], 24),
  ([(1, 135), (7, 9)], 24),
  ([(1, 9), (8, 135)], 93),
  ([(1, 144)], 12),
  ([(1, 111), (25, 33)], 144),
  ([(1, 141), (41, 3)], 72),
  ([(2, 39), (14, 105)], 144),
  ([(2, 144)], 24),
  ([(2, 131), (25, 13)], 93),
  ([(2, 143), (142, 1)], 144),
  ([(3, 137), (8, 7)], 41),
  ([(5, 78), (7, 66)], 72),
  ([(8, 76), (15, 68)], 142),
  ([(9, 125), (15, 19)], 120),
  ([(10, 13), (12, 131)], 142),
  ([(10, 144)], 120),
  ([(12, 139), (14, 4), (15, 1)], 145),
  ([(12, 144)], 144)
]
private def baseRup_12 : List Clause := [
  [(2, true), (8, true), (9, true), (145, true), (144, true)],
  [(2, true), (15, true)],
  [(24, true), (3, true)],
  [(24, true), (5, true)],
  [(24, true), (7, true)],
  [(93, true), (8, true)],
  [(12, true)],
  [(25, true), (144, true)],
  [(41, true), (72, true)],
  [(10, false), (142, false)],
  [(15, false), (145, false), (14, false)],
  [(144, false)],
  [(25, true)],
  [(2, false)],
  [(15, true)],
  [(14, true)],
  [(142, true)],
  [(145, false)],
  [(10, false)],
  [(8, false)],
  [(120, true)],
  [(9, true)],
  [(93, true)],
  []
]
set_option maxRecDepth 20000 in
private theorem no_valid_square_12 : ∀ col : Nat → Bool, ¬ ValidPythColoring 144 145 col :=
  checkUnsatCert_sound (eqs := baseEqs_12) (proof := baseRup_12) (by decide)

private def baseEqs_13 : List (List (Nat × Nat) × Nat) := [
  ([(1, 165), (2, 1), (7, 1), (11, 1), (169, 1)], 170),
  ([(1, 160), (2, 9)], 14),
  ([(1, 129), (2, 40)], 17),
  ([(1, 105), (2, 64)], 19),
  ([(1, 155), (7, 14)], 29),
  ([(1, 75), (11, 94)], 107),
  ([(1, 169)], 13),
  ([(1, 136), (29, 33)], 167),
  ([(2, 168), (13, 1)], 29),
  ([(2, 168), (167, 1)], 169),
  ([(7, 151), (15, 18)], 107),
  ([(11, 14), (13, 155)], 167),
  ([(11, 91), (15, 78)], 169),
  ([(13, 166), (14, 1), (17, 1), (19, 1)], 170),
  ([(13, 169)], 169)
]
private def baseRup_13 : List Clause := [
  [(2, true), (7, true), (11, true), (170, true), (169, true)],
  [(2, true), (14, true)],
  [(2, true), (17, true)],
  [(2, true), (19, true)],
  [(29, true), (7, true)],
  [(11, true), (107, true)],
  [(13, true)],
  [(29, true), (167, true)],
  [(2, false), (29, false)],
  [(167, false), (11, false)],
  [(19, false), (170, false), (17, false), (14, false)],
  [(169, false)],
  [(29, true)],
  [(2, false)],
  [(14, true)],
  [(17, true)],
  [(19, true)],
  [(167, true)],
  [(170, false)],
  [(11, false)],
  [(107, true)],
  [(15, true)],
  [(7, true)],
  []
]
set_option maxRecDepth 20000 in
private theorem no_valid_square_13 : ∀ col : Nat → Bool, ¬ ValidPythColoring 169 170 col :=
  checkUnsatCert_sound (eqs := baseEqs_13) (proof := baseRup_13) (by decide)


/-- **UNIVERSAL EXACT-SQUARE THEOREM**:
    For EVERY integer `k ≥ 8`, `A250026(k^2) = k^2 + 1`!
    Combines `rado_pyth_ge_n_plus_1` (lower bound), kernel-verified RUP refutations
    for `k ∈ {8, 9, 10, 11, 12, 13}`, and our pure-algebraic Frobenius + polynomial proof
    for all `k ≥ 14`. -/
theorem rado_pyth_exact_square (k : Nat) (hk : 8 ≤ k) :
    (∃ col : Nat → Bool, ValidPythColoring (k * k) (k * k) col) ∧
    (∀ col : Nat → Bool, ¬ ValidPythColoring (k * k) (k * k + 1) col) := by
  refine ⟨rado_pyth_ge_n_plus_1 (k * k) (by have : 64 ≤ k * k := Nat.mul_le_mul hk hk; omega), ?_⟩
  if h14 : 14 ≤ k then
    exact no_valid_square_ge_14 k h14
  else
    have hcases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_valid_square_08
    · exact no_valid_square_09
    · exact no_valid_square_10
    · exact no_valid_square_11
    · exact no_valid_square_12
    · exact no_valid_square_13

-- ============================================================================
-- SECTION 5: UNIVERSAL FROBENIUS-13 LOWER BOUND FOR ALL NON-SQUARES n >= 2
-- ============================================================================

def isFrobGap38 (r : Nat) : Bool :=
  r == 1 || r == 2 || r == 4 || r == 5 || r == 7 || r == 10 || r == 13

def frobM (n : Nat) : Nat :=
  let m0 := Nat.sqrt (n - 1) + 1
  if isFrobGap38 (m0 * m0 - n) then m0 + 1 else m0

def col1Reachable (n m z : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = n ∧ (∀ x ∈ xs, m ≤ x) ∧ sumSq xs = z * z

/-- Every positive excess `x^2 - 1` (`x ≥ 1`) is either `0`, `3`, `8`, or `≥ 15`,
    so a sum of terms `x^2 - 1` can NEVER equal any of the 7 gaps of ⟨3, 8⟩! -/
theorem excessSum_one_not_gap38 (xs : List Nat) (h1 : ∀ x ∈ xs, 1 ≤ x) :
    isFrobGap38 (excessSum 1 xs) = false := by
  suffices h : excessSum 1 xs = 0 ∨ excessSum 1 xs = 3 ∨ excessSum 1 xs = 6 ∨
      excessSum 1 xs = 8 ∨ excessSum 1 xs = 9 ∨ excessSum 1 xs = 11 ∨
      excessSum 1 xs = 12 ∨ 14 ≤ excessSum 1 xs by
    rcases h with h0 | h3 | h6 | h8 | h9 | h11 | h12 | h14
    · simp [isFrobGap38, h0]
    · simp [isFrobGap38, h3]
    · simp [isFrobGap38, h6]
    · simp [isFrobGap38, h8]
    · simp [isFrobGap38, h9]
    · simp [isFrobGap38, h11]
    · simp [isFrobGap38, h12]
    · unfold isFrobGap38
      have : (excessSum 1 xs == 1) = false := beq_false_of_ne (by omega)
      have : (excessSum 1 xs == 2) = false := beq_false_of_ne (by omega)
      have : (excessSum 1 xs == 4) = false := beq_false_of_ne (by omega)
      have : (excessSum 1 xs == 5) = false := beq_false_of_ne (by omega)
      have : (excessSum 1 xs == 7) = false := beq_false_of_ne (by omega)
      have : (excessSum 1 xs == 10) = false := beq_false_of_ne (by omega)
      have : (excessSum 1 xs == 13) = false := beq_false_of_ne (by omega)
      simp_all
  induction xs with
  | nil => left; rfl
  | cons a tl ih =>
    have ha1 : 1 ≤ a := h1 a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
    have hstep : a * a - 1 = 0 ∨ a * a - 1 = 3 ∨ a * a - 1 = 8 ∨ 15 ≤ a * a - 1 := by
      if ha1' : a = 1 then left; subst ha1'; decide
      else if ha2 : a = 2 then right; left; subst ha2; decide
      else if ha3 : a = 3 then right; right; left; subst ha3; decide
      else
        right; right; right
        have h4 : 4 ≤ a := by omega
        have h16 : 16 ≤ a * a := Nat.mul_le_mul h4 h4
        omega
    simp only [excessSum, Nat.mul_one]
    rcases hstep with hs | hs | hs | hs <;> rcases htl with ht | ht | ht | ht | ht | ht | ht | ht <;> omega

/-- **UNIVERSAL FROBENIUS-13 LOWER BOUND THEOREM**:
    For EVERY non-square integer `n ≥ 2` and any `z1 < z2` such that `n * frobM(n)^2 ≤ z1^2`
    and no `z ∈ [1, z2 - 1] \ {z1}` is representable as a sum of `n` squares `≥ frobM(n)`,
    there exists a valid 2-coloring of `{1, ..., z2 - 1}` — proving `A250026(n) ≥ z_2(n, frobM(n))`!
    (Empirically sharp with ZERO error on all 951 integers `n = 50..1000`!) -/
theorem rado_pyth_frobenius_lower (n z1 z2 : Nat)
    (hn : 2 ≤ n)
    (hz1 : n * (frobM n * frobM n) ≤ z1 * z1)
    (hlt : z1 < z2)
    (hno : ∀ z, 1 ≤ z → z < z2 → z ≠ z1 → ¬ col1Reachable n (frobM n) z) :
    ∃ col : Nat → Bool, ValidPythColoring n (z2 - 1) col := by
  let m0 := Nat.sqrt (n - 1) + 1
  let m := frobM n
  have hm0_lo : (m0 - 1) * (m0 - 1) < n := by
    have hs : Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n - 1 := Nat.sqrt_le (n - 1)
    have heq : m0 - 1 = Nat.sqrt (n - 1) := by omega
    rw [heq]; omega
  -- Color {1..m-1} U {z1} as false (Red), and {m..z2-1} \ {z1} as true (Blue)!
  refine ⟨fun x => decide (m ≤ x ∧ x ≠ z1), ?_, ?_⟩
  · -- Color false (Red) has NO monochromatic solution!
    intro xs z hlen hxs hz1_ge hz_le hzc heq
    have hmin1 : ∀ x ∈ xs, 1 ≤ x := fun x hx => (hxs x hx).1
    have hz_red : z < m ∨ z = z1 := by
      simp only [decide_eq_false_iff_not, not_and] at hzc
      if hzm : m ≤ z then
        right
        if hzeq : z = z1 then exact hzeq else exact False.elim (hzc hzm hzeq)
      else
        left; omega
    have hm_le_z1 : m ≤ z1 := by
      have h1 : m * m ≤ n * (m * m) := Nat.le_mul_of_pos_left (m * m) (by omega)
      have h2 : m * m ≤ z1 * z1 := Nat.le_trans h1 hz1
      if hltm : z1 < m then
        have : z1 * z1 < m * m := Nat.mul_lt_mul_of_lt_of_le hltm (by omega) (by omega)
        omega
      else omega
    have hz_le_z1 : z ≤ z1 := by rcases hz_red with h | rfl <;> omega
    -- Hence z1 cannot appear in xs (since z1^2 + (n-1)*1 > z1^2 >= z^2)!
    have hxs_lt_m : ∀ x ∈ xs, x < m := by
      intro x hx
      have hc := (hxs x hx).2.2
      simp only [decide_eq_false_iff_not, not_and] at hc
      if hxm : m ≤ x then
        exfalso
        have hxz1 : x = z1 := if he : x = z1 then he else False.elim (hc hxm he)
        have hge := sumSq_ge_mem_plus_min hx hmin1
        rw [hxz1, hlen] at hge
        have hzsq : z * z ≤ z1 * z1 := Nat.mul_le_mul hz_le_z1 hz_le_z1
        omega
      else omega
    -- So all x in xs satisfy x <= m - 1!
    have hle_m1 : ∀ x ∈ xs, x ≤ m - 1 := fun x hx => by have := hxs_lt_m x hx; omega
    have hhi := sumSq_le_mul_sq hle_m1
    rw [hlen] at hhi
    -- Therefore z cannot be z1 (since n*(m-1)^2 < n*m^2 <= z1^2)!
    rcases hz_red with hzm | rfl
    · -- z < m: split on whether frobM n = m0 or m0 + 1!
      have hlo := sumSq_ge_mul_sq hmin1
      rw [hlen] at hlo
      dsimp only [m, frobM] at hzm
      split at hzm
      · -- Gap case: isFrobGap38 (m0*m0 - n) = true, m = m0 + 1, so z <= m0!
        rename_i hgap
        if hzeq : z = m0 then
          -- z = m0: excessSum 1 xs = m0*m0 - n, contradicting excessSum_one_not_gap38!
          have hsum := sumSq_eq_base_plus_excess hmin1
          rw [hlen, Nat.mul_one] at hsum
          have hex : excessSum 1 xs = m0 * m0 - n := by rw [← hzeq]; omega
          have hng := excessSum_one_not_gap38 xs hmin1
          rw [hex, hgap] at hng
          cases hng
        else
          have hzle : z ≤ m0 - 1 := by omega
          have hzsq : z * z ≤ (m0 - 1) * (m0 - 1) := Nat.mul_le_mul hzle hzle
          omega
      · -- Standard case: m = m0, so z <= m0 - 1 => z^2 <= (m0 - 1)^2 < n <= sumSq xs!
        have hzle : z ≤ m0 - 1 := by omega
        have hzsq : z * z ≤ (m0 - 1) * (m0 - 1) := Nat.mul_le_mul hzle hzle
        omega
    · -- z = z1: sumSq xs <= n*(m-1)^2 < n*m^2 <= z1^2!
      have hm_pos : 1 ≤ m := by
        dsimp only [m, frobM]; split <;> omega
      have hlt_sq : (m - 1) * (m - 1) < m * m := by
        have h1 : m - 1 < m := by omega
        exact Nat.mul_lt_mul_of_lt_of_le h1 (by omega) (by omega)
      have hlt_n : n * ((m - 1) * (m - 1)) < n * (m * m) :=
        Nat.mul_lt_mul_of_pos_left hlt_sq (by omega)
      dsimp only [m] at hlt_n hhi
      omega
  · -- Color true (Blue) = {m..z2-1} \ {z1} has NO monochromatic solution by `hno`!
    intro xs z hlen hxs hz1_ge hz_le hzc heq
    simp only [decide_eq_true_eq] at hzc
    have hmin_m : ∀ x ∈ xs, m ≤ x := by
      intro x hx
      have hc := (hxs x hx).2.2
      simp only [decide_eq_true_eq] at hc
      exact hc.1
    exact hno z hz1_ge (by omega) hzc.2 ⟨xs, hlen, hmin_m, heq⟩

/-- Clean closed-form unified lower bound for EVERY integer `n ≥ 2` (squares and non-squares alike!):
    - On squares `n = k^2`: gives `ValidPythColoring (k^2) (k^2)` (i.e. `a(k^2) ≥ k^2 + 1`).
    - On non-squares: gives `a(n) ≥ ⌈frobM(n) * √n⌉ + 1` (jumping by `+√n` on all 7 Frobenius-13 gaps!). -/
theorem rado_pyth_frobenius_sqrt_lower (n : Nat)
    (hn : 2 ≤ n) :
    ∃ col : Nat → Bool,
      ValidPythColoring n (Nat.sqrt (n * (frobM n * frobM n) - 1) + 1) col := by
  let m := frobM n
  let z1 := Nat.sqrt (n * (m * m) - 1) + 1
  have hm_pos : 1 ≤ m := by dsimp only [m, frobM]; split <;> omega
  have hnm_pos : 1 ≤ n * (m * m) := by
    have : 1 ≤ m * m := Nat.mul_le_mul hm_pos hm_pos
    have : 1 * 1 ≤ n * (m * m) := Nat.mul_le_mul (by omega) this
    omega
  have hz1_ge : n * (frobM n * frobM n) ≤ z1 * z1 := by
    have hs : n * (m * m) - 1 < (Nat.sqrt (n * (m * m) - 1) + 1) * (Nat.sqrt (n * (m * m) - 1) + 1) :=
      Nat.lt_succ_sqrt (n * (m * m) - 1)
    dsimp only [z1, m] at *
    omega
  have hz1_prev : (z1 - 1) * (z1 - 1) < n * (frobM n * frobM n) := by
    have hs := Nat.sqrt_le (n * (m * m) - 1)
    have heq : z1 - 1 = Nat.sqrt (n * (m * m) - 1) := by dsimp only [z1]; omega
    rw [heq]; dsimp only [m] at *; omega
  have hret := rado_pyth_frobenius_lower n z1 (z1 + 1) hn hz1_ge (by omega) (by
    intro z _ hlt hne ⟨xs, hlen, hmin, heq⟩
    have hle : z ≤ z1 - 1 := by omega
    have hzsq : z * z ≤ (z1 - 1) * (z1 - 1) := Nat.mul_le_mul hle hle
    have hlo := sumSq_ge_mul_sq hmin
    rw [hlen] at hlo
    omega)
  simpa using hret

#print axioms rado_pyth_exact_square
#print axioms rado_pyth_frobenius_lower
#print axioms rado_pyth_frobenius_sqrt_lower
