import BlockPartition

/-! Partition the primes below a cutoff into disjoint bands with antitone endpoints. -/

namespace Fleet687.Bonferroni

open Finset Nat

def bandPrimes (x : ℕ) (edge : ℕ → ℕ) (n j : ℕ) : Finset ℕ :=
  if j<n then (primesLE x).filter (fun p => edge (j+1)<p ∧ p≤edge j)
  else (primesLE x).filter (fun p => 2<p ∧ p≤edge n)

def bandSeen (x : ℕ) (edge : ℕ → ℕ) (n : ℕ) : ℕ → Finset ℕ
  | 0 => {2}
  | j+1 => bandSeen x edge n j ∪ bandPrimes x edge n j

theorem bandSeen_before (x n j p : ℕ) (edge : ℕ → ℕ) (anti : Antitone edge) (size : j≤n) :
    p ∈ bandSeen x edge n j ↔ p=2 ∨
      (p≤x ∧ p.Prime ∧ edge j < p ∧ p≤edge 0) := by
  induction j with
  | zero =>
    simp only [bandSeen,mem_singleton]
    refine ⟨Or.inl,?_⟩
    rintro (two | ⟨_,_,lo,hi⟩)
    · exact two
    · omega
  | succ j ih =>
    have prev := ih (by omega : j≤n)
    have step := anti (show j≤j+1 by omega)
    have top := anti (Nat.zero_le j)
    simp only [bandSeen,mem_union,prev,bandPrimes,if_pos (by omega : j<n),
      mem_filter,mem_primesLE]
    constructor
    · rintro ((two | ⟨small,prime,lo,hi⟩) | ⟨⟨small,prime⟩,lo,hi⟩)
      · exact Or.inl two
      · exact Or.inr ⟨small,prime,lt_of_le_of_lt step lo,hi⟩
      · exact Or.inr ⟨small,prime,lo,hi.trans top⟩
    · rintro (two | ⟨small,prime,lo,hi⟩)
      · exact Or.inl (Or.inl two)
      · rcases le_or_gt p (edge j) with inside | above
        · exact Or.inr ⟨⟨small,prime⟩,lo,inside⟩
        · exact Or.inl (Or.inr ⟨small,prime,above,hi⟩)

theorem bandSeen_disjoint (x n j : ℕ) (edge : ℕ → ℕ) (anti : Antitone edge)
    (bottom : 2≤edge n) (size : j<n+1) : Disjoint (bandSeen x edge n j) (bandPrimes x edge n j) := by
  apply disjoint_left.mpr
  intro p old fresh
  have seen := (bandSeen_before x n j p edge anti (by omega)).mp old
  by_cases early : j<n
  · rw [bandPrimes,if_pos early] at fresh
    have cut := (mem_filter.mp fresh).2
    rcases seen with two | above
    · have lower : 2≤edge (j+1) := bottom.trans (anti (by omega))
      exact (not_lt_of_ge lower) (two ▸ cut.1)
    · exact (not_lt_of_ge cut.2) above.2.2.1
  · have last : j=n := by omega
    subst j
    rw [bandPrimes,if_neg (Nat.lt_irrefl n)] at fresh
    have cut := (mem_filter.mp fresh).2
    rcases seen with two | above
    · exact (Nat.lt_irrefl 2) (two ▸ cut.1)
    · exact (not_lt_of_ge cut.2) above.2.2.1

theorem bandSeen_full (x n : ℕ) (edge : ℕ → ℕ) (anti : Antitone edge)
    (hx : 2≤x) (top : x≤edge 0) : bandSeen x edge n (n+1)=primesLE x := by
  ext p
  simp only [bandSeen,mem_union,bandSeen_before x n n p edge anti le_rfl,
    bandPrimes,if_neg (Nat.lt_irrefl n),mem_filter,mem_primesLE]
  constructor
  · rintro ((rfl | ⟨a,b,_⟩) | ⟨a,_⟩)
    · exact ⟨hx,Nat.prime_two⟩
    · exact ⟨a,b⟩
    · exact a
  · rintro ⟨small,prime⟩
    have start := prime.two_le
    by_cases two : p=2
    · exact Or.inl (Or.inl two)
    by_cases bottom : p≤edge n
    · exact Or.inr ⟨⟨small,prime⟩,by omega,bottom⟩
    · exact Or.inl (Or.inr ⟨small,prime,by omega,small.trans top⟩)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.bandSeen_before
#print axioms Fleet687.Bonferroni.bandSeen_disjoint
#print axioms Fleet687.Bonferroni.bandSeen_full
