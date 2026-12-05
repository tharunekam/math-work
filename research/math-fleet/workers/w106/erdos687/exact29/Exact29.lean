import FormalConjectures.ErdosProblems.«687»
import Mathlib

/-! The 29-primorial covering length is 45. Each of thirty residue profiles
has an integer weight certificate excluding a cover of length 46. -/



namespace Fleet687.Exact29

private def witnessResidue : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 5 => 3
  | 7 => 2
  | 11 => 1
  | 13 => 10
  | 17 => 6
  | 19 => 4
  | 23 => 1
  | 29 => 22
  | _ => 0

private theorem cover45 : Green46.IsCoveredByResidues 29 45 := by
  have table : ∀ m : Fin 46, 1 ≤ m.val → ∃ p : Fin 30,
      p.val.Prime ∧ m.val % p.val = witnessResidue p.val % p.val := by decide
  refine ⟨witnessResidue, fun m hm => ?_⟩
  obtain ⟨h1, h45⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, hp, hit⟩ := table ⟨m, by omega⟩ h1
  exact ⟨p.val, by have := p.isLt; omega, hp, hit⟩

private def remaining : Finset ℕ := {7, 11, 13, 17, 19, 23, 29}

/-- The site represented by a weighted observation. -/
private def site (i : ℕ) : ℕ := (i - 1) % 46 + 1

/-- The entries n, n+46 and n+92 count copies of the same site. The samples
were found by linear programming; the Lean verifier below checks every
site and recomputes all seven row capacities from the samples themselves. -/
private def sample (a b c : ℕ) : Finset ℕ :=
  match a, b, c with
  | 0, 0, 0 => {1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 57, 59, 63, 65, 69, 75, 77, 83, 89, 103, 105, 109, 111, 115, 123, 129, 135}
  | 0, 0, 1 => {5, 7, 13, 17, 19, 23, 25, 29, 35, 37}
  | 0, 0, 2 => {11, 13, 19, 23, 25, 29, 31, 35, 41, 43}
  | 0, 0, 3 => {1, 5, 7, 11, 17, 19, 25, 29, 31, 35, 37, 41}
  | 0, 0, 4 => {1, 5, 7, 11, 13, 17, 23, 25, 31, 35, 37, 41, 43, 47, 53, 57, 59, 63, 69, 71, 77, 81, 87}
  | 0, 1, 0 => {9, 11, 17, 21, 23, 27, 29, 33, 39, 41}
  | 0, 1, 1 => {3, 5, 9, 15, 17, 23, 27, 29, 33, 35, 39, 45, 49, 55, 61, 63, 69, 73, 75, 79, 81, 85, 95, 101, 107, 115, 119, 121, 125, 127}
  | 0, 1, 2 => {3, 5, 9, 11, 15, 21, 23, 29, 33, 35, 39, 41, 45, 51, 55, 57, 61, 67, 69, 75, 79, 85, 91}
  | 0, 1, 3 => {5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45}
  | 0, 1, 4 => {3, 5, 11, 15, 17, 21, 23, 27, 33, 35}
  | 0, 2, 0 => {1, 3, 7, 9, 13, 19, 21, 27, 31, 33, 37, 39, 43, 49, 53, 55, 59, 65, 67, 73, 77, 83, 89}
  | 0, 2, 1 => {3, 7, 9, 13, 15, 19, 25, 27, 33, 37, 39, 43, 45, 49, 55, 59, 61, 65, 71, 73, 79, 83, 89}
  | 0, 2, 2 => {1, 3, 9, 13, 15, 19, 21, 25, 31, 33}
  | 0, 2, 3 => {7, 9, 15, 19, 21, 25, 27, 31, 37, 39}
  | 0, 2, 4 => {1, 3, 7, 13, 15, 21, 25, 27, 31, 33, 37, 43, 45, 59, 61, 67, 71, 73, 77, 79}
  | 1, 0, 0 => {2, 4, 8, 14, 16, 22, 26, 28, 32, 34, 38, 44, 46, 60, 62, 68, 72, 74, 78, 80}
  | 1, 0, 1 => {2, 4, 8, 10, 14, 20, 22, 28, 32, 34, 38, 40, 44, 50, 54, 56, 60, 66, 68, 74, 78, 84, 90}
  | 1, 0, 2 => {4, 8, 10, 14, 16, 20, 26, 28, 34, 38, 40, 44, 46, 50, 56, 60, 62, 66, 72, 74, 80, 84, 90}
  | 1, 0, 3 => {2, 4, 10, 14, 16, 20, 22, 26, 32, 34}
  | 1, 0, 4 => {8, 10, 16, 20, 22, 26, 28, 32, 38, 40}
  | 1, 1, 0 => {2, 6, 8, 12, 14, 18, 24, 26, 32, 36, 38, 42, 44, 48, 54, 58, 60, 64, 70, 72, 78, 82, 88}
  | 1, 1, 1 => {2, 8, 12, 14, 18, 20, 24, 30, 32, 38, 42, 44, 54, 58, 60, 64, 66, 70, 76, 78, 84, 90, 104, 106, 110, 112, 116, 124, 130, 136}
  | 1, 1, 2 => {6, 8, 14, 18, 20, 24, 26, 30, 36, 38}
  | 1, 1, 3 => {12, 14, 20, 24, 26, 30, 32, 36, 42, 44}
  | 1, 1, 4 => {2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 38, 42}
  | 1, 2, 0 => {4, 6, 12, 16, 18, 22, 24, 28, 34, 36}
  | 1, 2, 1 => {10, 12, 18, 22, 24, 28, 30, 34, 40, 42}
  | 1, 2, 2 => {4, 6, 10, 16, 18, 24, 28, 30, 34, 36, 40, 46, 50, 56, 62, 64, 70, 74, 76, 80, 82, 86, 96, 102, 108, 116, 120, 122, 126, 128}
  | 1, 2, 3 => {4, 6, 10, 12, 16, 22, 24, 30, 34, 36, 40, 42, 46, 52, 56, 58, 62, 68, 70, 76, 80, 86, 92}
  | 1, 2, 4 => {6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46}
  | _, _, _ => ∅

private def row (s : Finset ℕ) (p r : ℕ) : Finset ℕ :=
  s.filter fun i => site i % p = r

private def capacity (s : Finset ℕ) (p : ℕ) : ℕ :=
  (Finset.range p).sup fun r => (row s p r).card

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem capacity_table : ∀ a : Fin 2, ∀ b : Fin 3, ∀ c : Fin 5,
    let s := sample a.val b.val c.val
    (∀ i ∈ s, site i ∈ Finset.Icc 1 46 ∧ site i % 2 ≠ a.val ∧
      site i % 3 ≠ b.val ∧ site i % 5 ≠ c.val) ∧
    (∑ p ∈ remaining, capacity s p) < s.card := by decide +kernel

private theorem noCover46 : ¬ Green46.IsCoveredByResidues 29 46 := by
  rintro ⟨a, ha⟩
  let s := sample (a 2 % 2) (a 3 % 3) (a 5 % 5)
  obtain ⟨sites, bound⟩ := capacity_table ⟨a 2 % 2, Nat.mod_lt _ (by decide)⟩
    ⟨a 3 % 3, Nat.mod_lt _ (by decide)⟩ ⟨a 5 % 5, Nat.mod_lt _ (by decide)⟩
  have primes : ∀ p : Fin 30, p.val.Prime →
      p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val ∈ remaining := by decide
  let chosen (p : ℕ) := row s p (a p % p)
  have sub : s ⊆ remaining.biUnion chosen := by
    intro i hi
    obtain ⟨inRange, h2, h3, h5⟩ := sites i hi
    obtain ⟨p, h29, hp, hit⟩ := ha (site i) inRange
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

/-- Exact finite check at the tenth prime. -/
theorem Y_twenty_nine : Erdos687.Y 29 = 45 := by
  rw [Erdos687.Y]
  refine IsGreatest.csSup_eq ⟨cover45, ?_⟩
  intro y hy
  by_contra h
  obtain ⟨a, ha⟩ := hy
  apply noCover46
  refine ⟨a, fun m hm => ha m ?_⟩
  obtain ⟨h1, h46⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_Icc.mpr ⟨h1, by omega⟩

end Fleet687.Exact29


#print axioms Fleet687.Exact29.Y_twenty_nine
