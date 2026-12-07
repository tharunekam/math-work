import NearSquarePrimeWitness

namespace A154258.NearSquarePrimeWitness

/-- Disjoint prime-free blocks contained in gaps satisfy the required capacity
bound. The intervals may have different owners and different starting points. -/
theorem charge_disjoint_blocks {α β : Type*} [DecidableEq β]
    (bad : Finset α) (gaps : Finset β) (owner : α → β) (start : α → ℕ)
    (left length : β → ℕ) (H : ℕ) (routes : ∀ a ∈ bad, owner a ∈ gaps)
    (inside : ∀ a ∈ bad, left (owner a) ≤ start a ∧ start a + H ≤ left (owner a) + length (owner a))
    (disj : (bad : Set α).PairwiseDisjoint (fun a => Finset.Ico (start a) (start a + H))) :
    bad.card * H ^ 2 ≤ ∑ g ∈ gaps, (length g) ^ 2 := by
  classical
  apply charge_bad_blocks bad gaps owner length H routes
  intro g _
  let fiber := bad.filter (fun a => owner a = g)
  let blocks (a : α) := Finset.Ico (start a) (start a + H)
  have hfiber : (fiber : Set α) ⊆ (bad : Set α) := fun _ ha => (Finset.mem_filter.mp ha).1
  have hd : (fiber : Set α).PairwiseDisjoint blocks :=
    fun _ ha _ hb ne => disj (hfiber ha) (hfiber hb) ne
  have hs : fiber.biUnion blocks ⊆ Finset.Ico (left g) (left g + length g) := by
    intro n hn
    obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hb, howner⟩ := Finset.mem_filter.mp ha
    have bounds := inside a hb
    rw [howner] at bounds
    exact Finset.mem_Ico.mpr ⟨bounds.1.trans (Finset.mem_Ico.mp hmem).1,
      (Finset.mem_Ico.mp hmem).2.trans_le bounds.2⟩
  have count := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at count
  simpa [blocks, fiber, Nat.card_Ico, Finset.sum_const] using count

private theorem fib_double (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  rw [Nat.fib_add_two]
  have := Nat.fib_le_fib_succ (n := n)
  omega

/-- The squared Fibonacci summand can be chosen on the scale of the root, while
ensuring it is odd. The constants are absolute. -/
theorem choose_odd_square (m : ℕ) (hm : 1024 ≤ m) :
    ∃ j : ℕ, 1 < j ∧ Odd (Nat.fib j) ∧ 16 * Nat.fib j ^ 2 ≤ m ∧ m < 256 * Nat.fib j ^ 2 := by
  let y := Nat.sqrt (m / 16)
  have h8 : 8 ≤ y := Nat.le_sqrt'.mpr (by omega)
  let k := Nat.greatestFib y
  have hk : 3 ≤ k := Nat.le_greatestFib.mpr (show 2 ≤ y by omega)
  obtain ⟨t, he⟩ : ∃ t : ℕ, k = t + 3 := ⟨k - 3, by omega⟩
  have low : Nat.fib (t + 3) ≤ y := he ▸ Nat.fib_greatestFib_le y
  have high : y < Nat.fib (t + 4) := by
    have := Nat.lt_fib_greatestFib_add_one y
    change y < Nat.fib (k + 1) at this
    rwa [he] at this
  have h2 : Nat.fib (t+3) ≤ 2 * Nat.fib (t+2) := fib_double (t+1)
  have h3 : Nat.fib (t+4) ≤ 2 * Nat.fib (t+3) := fib_double (t+2)
  have mono : Nat.fib (t+2) ≤ Nat.fib (t+3) := Nat.fib_le_fib_succ (n := t+2)
  have cop := Nat.fib_coprime_fib_succ (t + 2)
  change Nat.Coprime (Nat.fib (t + 2)) (Nat.fib (t + 3)) at cop
  have someOdd : Nat.fib (t + 2) % 2 = 1 ∨ Nat.fib (t + 3) % 2 = 1 := by
    by_contra! h
    have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (show Nat.fib (t + 2) % 2 = 0 by omega))
      (Nat.dvd_of_mod_eq_zero (show Nat.fib (t + 3) % 2 = 0 by omega))
    rw [cop] at hd
    norm_num at hd
  obtain ⟨j, hj, oddj, jl, ju⟩ : ∃ j : ℕ, 1 < j ∧ Nat.fib j % 2 = 1 ∧
      Nat.fib j ≤ y ∧ y + 1 ≤ 4 * Nat.fib j := by
    rcases someOdd with h | h
    · exact ⟨t + 2, by omega, h, by omega, by omega⟩
    · exact ⟨t + 3, by omega, h, low, by omega⟩
  have lower := (Nat.pow_le_pow_left jl 2).trans (Nat.sqrt_le' (m / 16))
  have upper := (Nat.lt_succ_sqrt' (m / 16)).trans_le (Nat.pow_le_pow_left ju 2)
  have tight : (4 * Nat.fib j) ^ 2 = 16 * (Nat.fib j) ^ 2 := by ring
  refine ⟨j, hj, ⟨Nat.fib j / 2, by omega⟩, by omega, ?_⟩
  rw [tight] at upper
  omega

end A154258.NearSquarePrimeWitness

#print axioms A154258.NearSquarePrimeWitness.charge_disjoint_blocks
#print axioms A154258.NearSquarePrimeWitness.choose_odd_square
