import OffsetGrid
import BlockPartition

namespace Fleet687.Bonferroni

open Finset Nat

def offsetEnd (c m j : ℕ) : ℕ := 2^(c*2^(m-j))

def offsetPrimes (x c m j : ℕ) : Finset ℕ :=
  if j<m then (primesLE x).filter (fun p => offsetEnd c m (j+1)<p ∧ p≤offsetEnd c m j)
  else (primesLE x).filter (fun p => 2<p ∧ p≤2^c)

def offsetSeen (x c m : ℕ) : ℕ → Finset ℕ
  | 0 => {2}
  | j+1 => offsetSeen x c m j ∪ offsetPrimes x c m j

private theorem offsetEnd_anti (c m : ℕ) {i j : ℕ} (ij : i≤j) :
    offsetEnd c m j ≤ offsetEnd c m i :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by decide) (by omega)))

theorem offsetSeen_before_bottom (x c m j p : ℕ) (size : j≤m) :
    p ∈ offsetSeen x c m j ↔ p=2 ∨
      (p≤x ∧ p.Prime ∧ offsetEnd c m j < p ∧ p≤offsetEnd c m 0) := by
  induction j with
  | zero =>
    simp only [offsetSeen,mem_singleton]
    refine ⟨Or.inl,?_⟩
    rintro (two | ⟨_,_,lo,hi⟩)
    · exact two
    · omega
  | succ j ih =>
    have prev := ih (by omega : j≤m)
    have order := offsetEnd_anti c m (i:=j) (j:=j+1) (by omega)
    have top := offsetEnd_anti c m (i:=0) (j:=j) (by omega)
    simp only [offsetSeen,mem_union,prev,offsetPrimes,if_pos (by omega : j<m),
      mem_filter,mem_primesLE]
    constructor
    · rintro ((two | ⟨small,prime,lo,hi⟩) | ⟨⟨small,prime⟩,lo,hi⟩)
      · exact Or.inl two
      · exact Or.inr ⟨small,prime,lt_of_le_of_lt order lo,hi⟩
      · exact Or.inr ⟨small,prime,lo,hi.trans top⟩
    · rintro (two | ⟨small,prime,lo,hi⟩)
      · exact Or.inl (Or.inl two)
      · rcases le_or_gt p (offsetEnd c m j) with inside | above
        · exact Or.inr ⟨⟨small,prime⟩,lo,inside⟩
        · exact Or.inl (Or.inr ⟨small,prime,above,hi⟩)

theorem offsetSeen_disjoint (x c m j : ℕ) (base : 0<c) (size : j<m+1) :
    Disjoint (offsetSeen x c m j) (offsetPrimes x c m j) := by
  apply disjoint_left.mpr
  intro p old fresh
  have seen := (offsetSeen_before_bottom x c m j p (by omega)).mp old
  by_cases early : j<m
  · rw [offsetPrimes,if_pos early] at fresh
    have cut := (mem_filter.mp fresh).2
    rcases seen with two | above
    · have exponent : 0<c*2^(m-(j+1)) := Nat.mul_pos base (by positivity)
      have lower : 2≤offsetEnd c m (j+1) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (by omega : 1≤c*2^(m-(j+1)))
      exact (not_lt_of_ge lower) (two ▸ cut.1)
    · exact (not_lt_of_ge cut.2) above.2.2.1
  · have last : j=m := by omega
    subst j
    rw [offsetPrimes,if_neg (by omega : ¬m<m)] at fresh
    have low := (mem_filter.mp fresh).2
    have cut : offsetEnd c m m=2^c := by simp [offsetEnd]
    rw [cut] at seen
    rcases seen with two | above
    · exact (Nat.lt_irrefl 2) (two ▸ low.1)
    · exact (not_lt_of_ge low.2) above.2.2.1

theorem offsetSeen_full (x c m : ℕ) (hx : 2≤x) (cover : x≤offsetEnd c m 0) :
    offsetSeen x c m (m+1) = primesLE x := by
  ext p
  have cut : offsetEnd c m m=2^c := by simp [offsetEnd]
  simp only [offsetSeen,mem_union,offsetSeen_before_bottom x c m m p le_rfl,
    offsetPrimes,if_neg (by omega : ¬m<m),mem_filter,mem_primesLE,cut]
  constructor
  · rintro ((rfl | ⟨a,b,_⟩) | ⟨a,_⟩)
    · exact ⟨hx,Nat.prime_two⟩
    · exact ⟨a,b⟩
    · exact a
  · rintro ⟨small,prime⟩
    have start := prime.two_le
    by_cases two : p=2
    · exact Or.inl (Or.inl two)
    by_cases bottom : p≤2^c
    · exact Or.inr ⟨⟨small,prime⟩,by omega,bottom⟩
    · exact Or.inl (Or.inr ⟨small,prime,by omega,small.trans cover⟩)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.offsetSeen_before_bottom
#print axioms Fleet687.Bonferroni.offsetSeen_disjoint
#print axioms Fleet687.Bonferroni.offsetSeen_full
