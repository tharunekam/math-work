module
prelude
public import CubicPriceFrequency
public import FifteenFourteenthsPrice

@[expose] public section
namespace Erdos41.CubicPriceFrequency

/-- Arithmetic margin for reindexing a row whose good ranks have density
strictly above 43/44. -/
theorem fortyfour_cap (v i k : Nat) (bound : v≤i^3) (rank : 430000*i≤440001*k) :
    14*v≤15*k^3 := by
  have ratio : 14*(440001:Nat)^3≤15*430000^3 := by decide +kernel
  have scaled : 430000^3*(14*v)≤430000^3*(15*k^3) := by
    calc 430000^3*(14*v) ≤ 430000^3*(14*i^3) :=
           Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
         _ = 14*(430000*i)^3 := by rw [Nat.mul_pow]; ac_rfl
         _ ≤ 14*(440001*k)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rank 3)
         _ = (14*440001^3)*k^3 := by rw [Nat.mul_pow]; ac_rfl
         _ ≤ (15*430000^3)*k^3 := Nat.mul_le_mul_right _ ratio
         _ = 430000^3*(15*k^3) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left scaled (by decide)

/-- Arbitrarily late prefixes have at least one unit-cubic violation per
44 ranks. The complementary good ranks are enumerated as another B₃ row. -/
theorem one_in_fortyfour (a : Nat → Nat) (row : StrictRow a) (N : Nat) :
    ∃n,N≤n ∧ 0<n ∧ 44*count (good a 1) n≤43*n := by
  apply Classical.byContradiction
  intro failure
  have dense (n : Nat) (late : N≤n) (pos : 0<n) : 43*n<44*count (good a 1) n := by
    by_cases bound : 44*count (good a 1) n≤43*n
    · exact False.elim (failure ⟨n,late,pos,bound⟩)
    · omega
  let limit (k : Nat) := (44*(k+1)+42)/43+N
  have chooseRank (k : Nat) : ∃i,i<limit k ∧ count (good a 1) i=k ∧ good a 1 i=true := by
    have enough := dense (limit k) (by unfold limit; omega) (by unfold limit; omega)
    have total : k<count (good a 1) (limit k) := by unfold limit at *; omega
    exact select_rank _ _ _ total
  let idx (k : Nat) := Classical.choose (chooseRank k)
  have numbered (k : Nat) : idx k<limit k ∧ count (good a 1) (idx k)=k ∧ good a 1 (idx k)=true :=
    Classical.choose_spec (chooseRank k)
  let b (k : Nat) := a (idx k)
  have increasing (k j : Nat) (lt : k<j) : idx k<idx j := by
    by_cases reverse : idx j≤idx k
    · have nondec := count_mono (good a 1) _ _ reverse
      rw [(numbered j).2.1,(numbered k).2.1] at nondec
      omega
    · omega
  have inject (i j : Nat) (eq : b i=b j) : i=j := by
    by_cases lt : i<j
    · exact False.elim ((Nat.ne_of_lt (row.1 _ _ (increasing _ _ lt))) eq)
    · by_cases gt : j<i
      · exact False.elim ((Nat.ne_of_lt (row.1 _ _ (increasing _ _ gt))) eq.symm)
      · omega
  have sub (x : Nat) (mem : ∃i,b i=x) : ∃i,a i=x := by
    obtain ⟨i,eq⟩ := mem
    exact ⟨idx i,eq⟩
  have unique : ListTripleBridge.Unique (fun x => ∃i,b i=x) :=
    fun xs ys hx hy nx ny eq => row.2 xs ys (fun x h => sub x (hx x h))
      (fun x h => sub x (hy x h)) nx ny eq
  obtain ⟨k,late,high⟩ := FifteenFourteenthsPrice.cofinal b inject unique (430000*(N+1))
  have before := (numbered k).1
  have rank : 430000*(idx k+1)≤440001*(k+1) := by unfold limit at before; omega
  have cap : b k≤(idx k+1)^3 := by
    have small : a (idx k)≤1*(idx k+1)^3 := of_decide_eq_true (numbered k).2.2
    simpa only [b,Nat.one_mul] using small
  exact Nat.not_lt_of_ge (fortyfour_cap (b k) (idx k+1) (k+1) cap rank) high

end Erdos41.CubicPriceFrequency
#print axioms Erdos41.CubicPriceFrequency.one_in_fortyfour
