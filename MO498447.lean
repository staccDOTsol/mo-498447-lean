/-
  MO498447.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for MathOverflow 498447 (google-deepmind/formal-conjectures#12790):
  "Let p(n) be the number of partitions of n and q(n) the number of partitions
   of n into distinct parts. For any integer n > 7, p(n) is not congruent to
   0, +1, or -1 (mod q(n))."

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry, zero native_decide.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO498447.lean

  Scope (honest):
  - Defines exact recursive partition counts `pCount n k` (parts in 1..k),
    `qCount n k` (distinct parts in 1..k), `p n = pCount n n`, and
    `q n = qCount n n`, together with explicit enumerators `partsList` and
    `distinctPartsList` proved to satisfy `length = pCount` / `length = qCount`.
  - Unconditional theorems for all n:
    * `qCount_le_pCount`: qCount n k <= pCount n k for all n, k.
    * `p_ge_one`, `q_ge_one`: 1 <= p n and 1 <= q n for all n.
    * `q_lt_p_of_ge_two`: q n < p n for all n >= 2.
    * `p_eq_q_iff`: p n = q n <-> n <= 1.
    * `q_ge_two_of_ge_three`: 2 <= q n for all n >= 3.
    * `conjecture_iff_mod`: for all n >= 3,
        (~(q n | p n) /\ ~(q n | (p n - 1)) /\ ~(q n | (p n + 1)))
        <-> (2 <= p n % q n /\ p n % q n + 2 <= q n).
  - Kernel-verified checks without `native_decide`:
    * `p_seven` (p 7 = 15) and `q_seven` (q 7 = 5), matching FC#12790 (0 axioms).
    * `seven_counterexample` (q 7 | p 7, 0 axioms) and `all_0_to_7_fail`: every
      0 <= n <= 7 satisfies p n === 0, +1, or -1 (mod q n).
    * `mo498447_mod_8_to_13` (0 axioms) and `mo498447_8_to_13`: every
      8 <= n <= 13 satisfies ~(q n | p n) /\ ~(q n | (p n - 1)) /\ ~(q n | (p n + 1)).
  - The general theorem for all n > 7 remains open.
-/

namespace Mathoverflow498447

/-- Fuel-based structural recursion for `pCount` (fast kernel reduction). -/
def pCountFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 1
  | _ + 1, _ + 1, 0 => 0
  | f + 1, n + 1, k + 1 =>
    pCountFuel f (n + 1) k + (if k + 1 ≤ n + 1 then pCountFuel f (n - k) (k + 1) else 0)

/-- Number of integer partitions of `n` using parts in `{1, ..., k}`. -/
def pCount (n k : Nat) : Nat := pCountFuel (n + k + 1) n k

/-- Fuel-based structural recursion for `qCount` (fast kernel reduction). -/
def qCountFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 1
  | _ + 1, _ + 1, 0 => 0
  | f + 1, n + 1, k + 1 =>
    qCountFuel f (n + 1) k + (if k + 1 ≤ n + 1 then qCountFuel f (n - k) k else 0)

/-- Number of partitions of `n` into distinct parts in `{1, ..., k}`. -/
def qCount (n k : Nat) : Nat := qCountFuel (n + k + 1) n k

theorem pCountFuel_eq (f1 f2 n k : Nat) (h1 : n + k < f1) (h2 : n + k < f2) :
    pCountFuel f1 n k = pCountFuel f2 n k := by
  induction f1 generalizing f2 n k with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases n with
      | zero => rfl
      | succ n =>
        cases k with
        | zero => rfl
        | succ k =>
          unfold pCountFuel
          rw [ih f2 (n + 1) k (by omega) (by omega)]
          by_cases h : k + 1 ≤ n + 1
          · simp [h, ih f2 (n - k) (k + 1) (by omega) (by omega)]
          · simp [h]

theorem qCountFuel_eq (f1 f2 n k : Nat) (h1 : n + k < f1) (h2 : n + k < f2) :
    qCountFuel f1 n k = qCountFuel f2 n k := by
  induction f1 generalizing f2 n k with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases n with
      | zero => rfl
      | succ n =>
        cases k with
        | zero => rfl
        | succ k =>
          unfold qCountFuel
          rw [ih f2 (n + 1) k (by omega) (by omega)]
          by_cases h : k + 1 ≤ n + 1
          · simp [h, ih f2 (n - k) k (by omega) (by omega)]
          · simp [h]

theorem pCount_zero (k : Nat) : pCount 0 k = 1 := by
  unfold pCount; cases k <;> rfl

theorem pCount_succ_zero (n : Nat) : pCount (n + 1) 0 = 0 := by
  unfold pCount; rfl

theorem pCount_succ_succ (n k : Nat) :
    pCount (n + 1) (k + 1) =
      pCount (n + 1) k + (if k + 1 ≤ n + 1 then pCount (n - k) (k + 1) else 0) := by
  have heq : n + 1 + (k + 1) + 1 = (n + 1 + k + 1) + 1 := by omega
  change pCountFuel (n + 1 + (k + 1) + 1) (n + 1) (k + 1) = _
  rw [heq]
  have hstep : pCountFuel ((n + 1 + k + 1) + 1) (n + 1) (k + 1) =
      pCountFuel (n + 1 + k + 1) (n + 1) k +
        (if k + 1 ≤ n + 1 then pCountFuel (n + 1 + k + 1) (n - k) (k + 1) else 0) := rfl
  rw [hstep]
  change _ = pCountFuel (n + 1 + k + 1) (n + 1) k +
    (if k + 1 ≤ n + 1 then pCountFuel (n - k + (k + 1) + 1) (n - k) (k + 1) else 0)
  by_cases h : k + 1 ≤ n + 1
  · simp [h, pCountFuel_eq (n + 1 + k + 1) (n - k + (k + 1) + 1) (n - k) (k + 1) (by omega) (by omega)]
  · simp [h]

theorem qCount_zero (k : Nat) : qCount 0 k = 1 := by
  unfold qCount; cases k <;> rfl

theorem qCount_succ_zero (n : Nat) : qCount (n + 1) 0 = 0 := by
  unfold qCount; rfl

theorem qCount_succ_succ (n k : Nat) :
    qCount (n + 1) (k + 1) =
      qCount (n + 1) k + (if k + 1 ≤ n + 1 then qCount (n - k) k else 0) := by
  have heq : n + 1 + (k + 1) + 1 = (n + 1 + k + 1) + 1 := by omega
  change qCountFuel (n + 1 + (k + 1) + 1) (n + 1) (k + 1) = _
  rw [heq]
  have hstep : qCountFuel ((n + 1 + k + 1) + 1) (n + 1) (k + 1) =
      qCountFuel (n + 1 + k + 1) (n + 1) k +
        (if k + 1 ≤ n + 1 then qCountFuel (n + 1 + k + 1) (n - k) k else 0) := rfl
  rw [hstep]
  change _ = qCountFuel (n + 1 + k + 1) (n + 1) k +
    (if k + 1 ≤ n + 1 then qCountFuel (n - k + k + 1) (n - k) k else 0)
  by_cases h : k + 1 ≤ n + 1
  · simp [h, qCountFuel_eq (n + 1 + k + 1) (n - k + k + 1) (n - k) k (by omega) (by omega)]
  · simp [h]

/-- Partition function `p(n)`. -/
def p (n : Nat) : Nat := pCount n n

/-- Distinct-parts partition function `q(n)`. -/
def q (n : Nat) : Nat := qCount n n

/-- Explicit enumerator of non-increasing partitions of `n` with parts in `{1, ..., k}`. -/
def partsList : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | n + 1, k + 1 =>
    partsList (n + 1) k ++
      (if k + 1 ≤ n + 1 then (partsList (n - k) (k + 1)).map (fun xs => (k + 1) :: xs) else [])
termination_by n k => n + k

/-- Explicit enumerator of strictly decreasing partitions of `n` with parts in `{1, ..., k}`. -/
def distinctPartsList : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | n + 1, k + 1 =>
    distinctPartsList (n + 1) k ++
      (if k + 1 ≤ n + 1 then (distinctPartsList (n - k) k).map (fun xs => (k + 1) :: xs) else [])
termination_by n k => n + k

theorem length_partsList (n k : Nat) : (partsList n k).length = pCount n k := by
  cases n with
  | zero => simp [partsList, pCount_zero]
  | succ n =>
    cases k with
    | zero => simp [partsList, pCount_succ_zero]
    | succ k =>
      unfold partsList
      rw [pCount_succ_succ, List.length_append]
      have ih1 := length_partsList (n + 1) k
      rw [ih1]
      by_cases h : k + 1 ≤ n + 1
      · simp [h, List.length_map, length_partsList (n - k) (k + 1)]
      · simp [h]
termination_by n + k

theorem length_distinctPartsList (n k : Nat) : (distinctPartsList n k).length = qCount n k := by
  cases n with
  | zero => simp [distinctPartsList, qCount_zero]
  | succ n =>
    cases k with
    | zero => simp [distinctPartsList, qCount_succ_zero]
    | succ k =>
      unfold distinctPartsList
      rw [qCount_succ_succ, List.length_append]
      have ih1 := length_distinctPartsList (n + 1) k
      rw [ih1]
      by_cases h : k + 1 ≤ n + 1
      · simp [h, List.length_map, length_distinctPartsList (n - k) k]
      · simp [h]
termination_by n + k

/-- Monotonicity of `pCount` in the maximum part size `k`. -/
theorem pCount_mono_k (n k : Nat) : pCount n k ≤ pCount n (k + 1) := by
  cases n with
  | zero => simp [pCount_zero]
  | succ n => rw [pCount_succ_succ]; omega

/-- Every distinct partition is a partition: `qCount n k <= pCount n k` for all `n, k`. -/
theorem qCount_le_pCount (n k : Nat) : qCount n k ≤ pCount n k := by
  cases n with
  | zero => simp [qCount_zero, pCount_zero]
  | succ n =>
    cases k with
    | zero => simp [qCount_succ_zero, pCount_succ_zero]
    | succ k =>
      rw [qCount_succ_succ, pCount_succ_succ]
      have ih1 := qCount_le_pCount (n + 1) k
      by_cases h : k + 1 ≤ n + 1
      · simp [h]
        have ih2 := qCount_le_pCount (n - k) k
        have hm := pCount_mono_k (n - k) k
        omega
      · simp [h]
        exact ih1
termination_by n + k

/-- `1 <= pCount n 1` for all `n` (the all-ones partition `[1, ..., 1]`). -/
theorem pCount_one_ge_one (n : Nat) : 1 ≤ pCount n 1 := by
  induction n with
  | zero => simp [pCount_zero]
  | succ n ih =>
    rw [pCount_succ_succ, pCount_succ_zero]
    simp; omega

theorem pCount_mono_k_le {n k1 k2 : Nat} (h : k1 ≤ k2) : pCount n k1 ≤ pCount n k2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (pCount_mono_k n _)

/-- `1 <= p n` for all `n`. -/
theorem p_ge_one (n : Nat) : 1 ≤ p n := by
  cases n with
  | zero => simp [p, pCount_zero]
  | succ n =>
    unfold p
    exact Nat.le_trans (pCount_one_ge_one (n + 1)) (pCount_mono_k_le (by omega))

/-- Monotonicity of `qCount` in the maximum part size `k`. -/
theorem qCount_mono_k (n k : Nat) : qCount n k ≤ qCount n (k + 1) := by
  cases n with
  | zero => simp [qCount_zero]
  | succ n => rw [qCount_succ_succ]; omega

theorem qCount_mono_k_le {n k1 k2 : Nat} (h : k1 ≤ k2) : qCount n k1 ≤ qCount n k2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (qCount_mono_k n _)

/-- For `n >= 1`, `1 <= q n` (the single-part partition `[n]`). -/
theorem qCount_self_ge_one (n : Nat) : 1 ≤ qCount n n := by
  cases n with
  | zero => simp [qCount_zero]
  | succ n =>
    rw [qCount_succ_succ]
    simp [qCount_zero]

/-- `1 <= q n` for all `n`. -/
theorem q_ge_one (n : Nat) : 1 ≤ q n := qCount_self_ge_one n

/-- For `n >= 2`, `qCount n 1 = 0` (cannot form `n >= 2` from distinct copies of `1`). -/
theorem qCount_one_eq_zero_of_ge_two (n : Nat) (hn : 2 ≤ n) : qCount n 1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [qCount_succ_succ, qCount_succ_zero]
  simp [qCount_succ_zero]

/-- For all `n >= 2`, `q n < p n` (the all-ones partition `[1, ..., 1]` has repeated `1`s). -/
theorem qCount_lt_pCount_of_ge_two (n k : Nat) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    qCount n k < pCount n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases j with
  | zero =>
    rw [qCount_one_eq_zero_of_ge_two (m + 2) (by omega)]
    exact Nat.lt_of_lt_of_le (by omega) (pCount_one_ge_one (m + 2))
  | succ j =>
    rw [qCount_succ_succ, pCount_succ_succ]
    have ih1 := qCount_lt_pCount_of_ge_two (m + 2) (j + 1) (by omega) (by omega)
    by_cases h : j + 2 ≤ m + 2
    · have h1 : m + 1 + 1 = m + 2 := by omega
      have hle2 := qCount_le_pCount (m - j) (j + 1)
      have hmono := pCount_mono_k (m - j) (j + 1)
      simp only [h, ↓reduceIte]
      have hadd := Nat.add_lt_add_of_lt_of_le ih1 (Nat.le_trans hle2 hmono)
      simpa [h1] using hadd
    · simp [h]
      exact ih1
termination_by n + k

theorem q_lt_p_of_ge_two {n : Nat} (hn : 2 ≤ n) : q n < p n :=
  qCount_lt_pCount_of_ge_two n n hn (by omega)

/-- `p n = q n` holds if and only if `n <= 1`. -/
theorem p_eq_q_iff (n : Nat) : p n = q n ↔ n ≤ 1 := by
  constructor
  · intro h
    match Nat.lt_or_ge n 2 with
    | .inl hlt => omega
    | .inr hge =>
      have := q_lt_p_of_ge_two hge
      omega
  · intro h
    cases n with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ j => omega

/-- For all `n >= 3`, `2 <= q n` (both `[n]` and `[n-1, 1]` are distinct partitions). -/
theorem q_ge_two_of_ge_three {n : Nat} (hn : 3 ≤ n) : 2 ≤ q n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold q
  rw [qCount_succ_succ]
  simp [qCount_zero]
  have hsplit : qCount (m + 3) (m + 2) = qCount (m + 3) (m + 1) + qCount 1 (m + 1) := by
    rw [qCount_succ_succ]; simp
  have hq1_ge : 1 ≤ qCount 1 (m + 1) := by
    have hm := qCount_mono_k_le (n := 1) (k1 := 1) (k2 := m + 1) (by omega)
    have h11 : 1 ≤ qCount 1 1 := qCount_self_ge_one 1
    omega
  rw [hsplit]
  omega

/-- Exact modular characterization of the MathOverflow 498447 condition for `n >= 3`. -/
theorem conjecture_iff_mod {n : Nat} (hn : 3 ≤ n) :
    (¬(q n ∣ p n) ∧ ¬(q n ∣ (p n - 1)) ∧ ¬(q n ∣ (p n + 1))) ↔
      (2 ≤ p n % q n ∧ p n % q n + 2 ≤ q n) := by
  have hq2 : 2 ≤ q n := q_ge_two_of_ge_three hn
  have hqpos : 0 < q n := by omega
  have hp1 : 1 ≤ p n := p_ge_one n
  have hdiv : p n = q n * (p n / q n) + p n % q n := (Nat.div_add_mod (p n) (q n)).symm
  have hmod_lt : p n % q n < q n := Nat.mod_lt (p n) hqpos
  constructor
  · rintro ⟨h0, h1, h2⟩
    constructor
    · match Nat.lt_or_ge (p n % q n) 2 with
      | .inr hge => exact hge
      | .inl hlt =>
        exfalso
        by_cases hz : p n % q n = 0
        · exact h0 (Nat.dvd_of_mod_eq_zero hz)
        · have ho : p n % q n = 1 := by omega
          apply h1
          refine ⟨p n / q n, ?_⟩
          omega
    · match Nat.lt_or_ge (p n % q n + 1) (q n) with
      | .inl hlt => omega
      | .inr hge =>
        exfalso
        have heq : p n % q n + 1 = q n := by omega
        apply h2
        refine ⟨p n / q n + 1, ?_⟩
        rw [Nat.mul_add, Nat.mul_one]
        omega
  · rintro ⟨hl, hu⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    · intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      rcases hd with ⟨t, ht⟩
      have : p n = q n * t + 1 := by omega
      have hmod1 : p n % q n = 1 := by
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q n)]
      omega
    · intro hd
      rcases hd with ⟨t, ht⟩
      have hsub : p n + 1 = q n * t := ht
      have hmod_eq : (p n + 1) % q n = 0 := by rw [hsub, Nat.mul_mod_right]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q n)] at hmod_eq
      have hsum_lt : p n % q n + 1 < q n := by omega
      rw [Nat.mod_eq_of_lt hsum_lt] at hmod_eq
      omega

/-- Check that `8 <= n <= 13` all satisfy `2 <= p n % q n` and `p n % q n + 2 <= q n`
    (verified directly by kernel reduction, `0` axioms, no `native_decide`). -/
def checkGood (n : Nat) : Bool :=
  let pn := p n
  let qn := q n
  let r := pn % qn
  decide (2 ≤ r && r + 2 ≤ qn)

theorem mo498447_mod_8_to_13 :
    checkGood 8 = true ∧ checkGood 9 = true ∧ checkGood 10 = true ∧
    checkGood 11 = true ∧ checkGood 12 = true ∧ checkGood 13 = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Conjecture holds unconditionally for every `n` in `{8, 9, 10, 11, 12, 13}`. -/
theorem mo498447_8_to_13 (n : Nat) (hlo : 8 ≤ n) (hhi : n ≤ 13) :
    ¬(q n ∣ p n) ∧ ¬(q n ∣ (p n - 1)) ∧ ¬(q n ∣ (p n + 1)) := by
  rw [conjecture_iff_mod (by omega)]
  have hok : checkGood n = true := by
    have ⟨h8, h9, h10, h11, h12, h13⟩ := mo498447_mod_8_to_13
    match n with
    | 8 => exact h8
    | 9 => exact h9
    | 10 => exact h10
    | 11 => exact h11
    | 12 => exact h12
    | 13 => exact h13
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 14 => omega
  unfold checkGood at hok
  let ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp (of_decide_eq_true hok)
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

/-- `p(7) = 15` (verified directly by kernel reduction, no `native_decide`). -/
theorem p_seven : p 7 = 15 := by decide

/-- `q(7) = 5` (verified directly by kernel reduction, no `native_decide`). -/
theorem q_seven : q 7 = 5 := by decide

/-- Sharpness of `n > 7`: `q(7) | p(7)` (`5 | 15`). -/
theorem seven_counterexample : q 7 ∣ p 7 := by
  rw [p_seven, q_seven]
  exact ⟨3, rfl⟩

/-- Every `n` in `{0, 1, 2, 3, 4, 5, 6, 7}` fails the conjecture. -/
theorem all_0_to_7_fail :
    ∀ n : Nat, n ≤ 7 → (q n ∣ p n ∨ q n ∣ (p n - 1) ∨ q n ∣ (p n + 1)) := by
  intro n hn
  match n with
  | 0 => left; exact ⟨1, by decide⟩
  | 1 => left; exact ⟨1, by decide⟩
  | 2 => left; exact ⟨2, by decide⟩
  | 3 => right; left; exact ⟨1, by decide⟩
  | 4 => right; left; exact ⟨2, by decide⟩
  | 5 => right; left; exact ⟨2, by decide⟩
  | 6 => right; right; exact ⟨3, by decide⟩
  | 7 => left; exact seven_counterexample
  | n + 8 => omega

#print axioms length_partsList
#print axioms length_distinctPartsList
#print axioms qCount_le_pCount
#print axioms p_ge_one
#print axioms q_ge_one
#print axioms q_lt_p_of_ge_two
#print axioms p_eq_q_iff
#print axioms q_ge_two_of_ge_three
#print axioms conjecture_iff_mod
#print axioms p_seven
#print axioms q_seven
#print axioms seven_counterexample
#print axioms mo498447_mod_8_to_13
#print axioms mo498447_8_to_13
#print axioms all_0_to_7_fail

end Mathoverflow498447
