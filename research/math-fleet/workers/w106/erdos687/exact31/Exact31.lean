import FormalConjectures.ErdosProblems.«687»
import Mathlib

/-! The 31-primorial covering length is 57. Each of thirty residue profiles
has an integer weight certificate excluding a cover of length 58. -/



namespace Fleet687.Exact31

private def witnessResidue : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 5 => 4
  | 7 => 1
  | 11 => 7
  | 13 => 3
  | 17 => 12
  | 19 => 10
  | 23 => 6
  | 29 => 28
  | 31 => 30
  | _ => 0

private theorem cover57 : Green46.IsCoveredByResidues 31 57 := by
  have table : ∀ m : Fin 58, 1 ≤ m.val → ∃ p : Fin 32,
      p.val.Prime ∧ m.val % p.val = witnessResidue p.val % p.val := by decide
  refine ⟨witnessResidue, fun m hm => ?_⟩
  obtain ⟨h1, h57⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, hp, hit⟩ := table ⟨m, by omega⟩ h1
  exact ⟨p.val, by have := p.isLt; omega, hp, hit⟩

private def remaining : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31}

/-- The site represented by a weighted observation. -/
private def site (i : ℕ) : ℕ := (i - 1) % 58 + 1

/-- The entries n and n+58 count copies of the same site. The samples were found by
integer linear programming. The Lean verifier below checks every
site and recomputes all eight row capacities from the samples themselves. -/
private def sample (a b c : ℕ) : Finset ℕ :=
  match a, b, c with
  | 0, 0, 0 => {1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 71, 75, 77, 81, 87, 89, 95}
  | 0, 0, 1 => {5, 7, 13, 17, 19, 23, 25, 29, 35, 37, 43, 47, 49, 53, 55, 63, 75, 81, 83, 87, 93, 95}
  | 0, 0, 2 => {1, 5, 11, 13, 19, 23, 25, 29, 31, 35, 41, 43, 49, 53, 55}
  | 0, 0, 3 => {1, 5, 7, 11, 17, 19, 25, 29, 31, 35, 37, 41, 47, 49, 55, 75, 77, 83, 87, 89, 95, 107}
  | 0, 0, 4 => {1, 5, 7, 11, 13, 17, 23, 25, 31, 35, 37, 41, 43, 47, 53, 55}
  | 0, 1, 0 => {3, 9, 11, 17, 21, 23, 27, 29, 33, 39, 41, 47, 51, 53, 57, 67, 79, 85, 87, 91, 97, 99}
  | 0, 1, 1 => {3, 5, 9, 15, 17, 23, 27, 29, 33, 35, 39, 45, 47, 53, 57}
  | 0, 1, 2 => {3, 5, 9, 11, 15, 21, 23, 29, 33, 35, 39, 41, 45, 51, 53, 79, 81, 87, 91, 93, 99, 111}
  | 0, 1, 3 => {5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 47, 51, 57, 75, 79, 85, 87, 93, 99, 103}
  | 0, 1, 4 => {3, 5, 11, 15, 17, 21, 23, 27, 33, 35, 41, 45, 47, 51, 53, 57}
  | 0, 2, 0 => {1, 3, 7, 9, 13, 19, 21, 27, 31, 33, 39, 51, 57}
  | 0, 2, 1 => {3, 7, 9, 13, 15, 19, 25, 27, 33, 37, 39, 43, 45, 49, 55, 57}
  | 0, 2, 2 => {1, 3, 9, 13, 15, 19, 21, 25, 31, 33, 39, 43, 45, 49, 51, 55}
  | 0, 2, 3 => {1, 7, 19, 25, 27, 31, 37, 39, 45, 49, 51, 55, 57}
  | 0, 2, 4 => {1, 3, 7, 13, 15, 21, 25, 27, 31, 33, 37, 43, 45, 51, 55}
  | 1, 0, 0 => {2, 4, 8, 14, 16, 22, 26, 28, 32, 34, 38, 44, 46, 52, 56}
  | 1, 0, 1 => {2, 4, 8, 10, 14, 20, 22, 28, 32, 34, 40, 52, 58}
  | 1, 0, 2 => {4, 8, 10, 14, 16, 20, 26, 28, 34, 38, 40, 44, 46, 50, 56, 58}
  | 1, 0, 3 => {2, 4, 10, 14, 16, 20, 22, 26, 32, 34, 40, 44, 46, 50, 52, 56}
  | 1, 0, 4 => {2, 8, 20, 26, 28, 32, 38, 40, 46, 50, 52, 56, 58}
  | 1, 1, 0 => {2, 6, 8, 12, 14, 18, 24, 26, 32, 36, 38, 42, 44, 48, 54, 56}
  | 1, 1, 1 => {2, 8, 12, 14, 18, 20, 24, 30, 32, 38, 42, 44, 48, 50, 54, 72, 76, 78, 82, 88, 90, 96}
  | 1, 1, 2 => {6, 8, 14, 18, 20, 24, 26, 30, 36, 38, 44, 48, 50, 54, 56, 64, 76, 82, 84, 88, 94, 96}
  | 1, 1, 3 => {2, 6, 12, 14, 20, 24, 26, 30, 32, 36, 42, 44, 50, 54, 56}
  | 1, 1, 4 => {2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 38, 42, 48, 50, 56, 76, 78, 84, 88, 90, 96, 108}
  | 1, 2, 0 => {4, 6, 12, 16, 18, 22, 24, 28, 34, 36, 42, 46, 48, 52, 54, 58}
  | 1, 2, 1 => {4, 10, 12, 18, 22, 24, 28, 30, 34, 40, 42, 48, 52, 54, 58, 68, 80, 86, 88, 92, 98, 100}
  | 1, 2, 2 => {4, 6, 10, 16, 18, 24, 28, 30, 34, 36, 40, 46, 48, 54, 58}
  | 1, 2, 3 => {4, 6, 10, 12, 16, 22, 24, 30, 34, 36, 40, 42, 46, 52, 54, 80, 82, 88, 92, 94, 100, 112}
  | 1, 2, 4 => {6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 48, 52, 58, 76, 80, 86, 88, 94, 100, 104}
  | _, _, _ => ∅

private def row (s : Finset ℕ) (p r : ℕ) : Finset ℕ :=
  s.filter fun i => site i % p = r

private def capacity (s : Finset ℕ) (p : ℕ) : ℕ :=
  (Finset.range p).sup fun r => (row s p r).card

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
private theorem capacity_table : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 5,
    let s := sample a.val b.val c.val
    (∀ i ∈ s, site i ∈ Finset.Icc 1 58 ∧ site i % 2 ≠ a.val ∧
      site i % 3 ≠ b.val ∧ site i % 5 ≠ c.val) ∧
    (∑ p ∈ remaining, capacity s p) < s.card := by decide +kernel

private theorem noCover58 : ¬ Green46.IsCoveredByResidues 31 58 := by
  rintro ⟨a, ha⟩
  let s := sample (a 2 % 2) (a 3 % 3) (a 5 % 5)
  obtain ⟨sites, bound⟩ := capacity_table ⟨a 2 % 2, Nat.mod_lt _ (by decide)⟩
    ⟨a 3 % 3, Nat.mod_lt _ (by decide)⟩ ⟨a 5 % 5, Nat.mod_lt _ (by decide)⟩
  have primes : ∀ p : Fin 32, p.val.Prime →
      p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val ∈ remaining := by decide
  let chosen (p : ℕ) := row s p (a p % p)
  have sub : s ⊆ remaining.biUnion chosen := by
    intro i hi
    obtain ⟨inRange, h2, h3, h5⟩ := sites i hi
    obtain ⟨p, h31, hp, hit⟩ := ha (site i) inRange
    change site i % p = a p % p at hit
    rcases primes ⟨p, by omega⟩ hp with h | h | h | h
    · change p = 2 at h
      exact False.elim (h2 (h ▸ hit))
    · change p = 3 at h
      exact False.elim (h3 (h ▸ hit))
    · change p = 5 at h
      exact False.elim (h5 (h ▸ hit))
    · exact Finset.mem_biUnion.mpr ⟨p, h, Finset.mem_filter.mpr ⟨hi, hit⟩⟩
  have rowBound : ∀ p ∈ remaining, (chosen p).card ≤ capacity s p := by
    intro p hp
    have pos : ∀ t ∈ remaining, 0 < t := by decide
    exact Finset.le_sup (f := fun r => (row s p r).card)
      (Finset.mem_range.mpr (Nat.mod_lt _ (pos p hp)))
  have impossible : s.card ≤ ∑ p ∈ remaining, capacity s p :=
    (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum rowBound))
  exact (Nat.not_lt_of_ge impossible) bound

/-- Exact finite check at the eleventh prime. -/
theorem Y_thirty_one : Erdos687.Y 31 = 57 := by
  rw [Erdos687.Y]
  refine IsGreatest.csSup_eq ⟨cover57, ?_⟩
  intro y hy
  by_contra h
  obtain ⟨a, ha⟩ := hy
  apply noCover58
  refine ⟨a, fun m hm => ha m ?_⟩
  obtain ⟨h1, h58⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_Icc.mpr ⟨h1, by omega⟩

end Fleet687.Exact31


#print axioms Fleet687.Exact31.Y_thirty_one
