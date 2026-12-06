import FiveFinite

set_option autoImplicit false

namespace A154258.Five
open Nat

private def companions : List Nat := [1,2,3,5,8,13,21,34]
private def finiteEligible : List Nat := ordinary.flatMap fun a =>
  (companions.filter fun b => a%2==1 || b%2==1).map fun b => a+b^2
private def four (x : Nat) : Bool :=
  finiteEligible.contains x && finiteEligible.contains (x+1) &&
    finiteEligible.contains (x+2) && finiteEligible.contains (x+3)

theorem eligible_four_table :
    (finiteEligible.filter four).eraseDups.mergeSort = [2,3,4,9,25,169,441] := by decide

private theorem eligible_member {n : ℕ} (h : Eligible n) (hn : n≤1502) : n ∈ finiteEligible := by
  obtain ⟨s,t,hs,ht,hodd,eq⟩ := h
  have si : s≤16 := by
    by_contra! large
    have ub := fib_mono (show 17≤s by omega)
    change 1597≤fib s at ub
    omega
  have ti : t≤9 := by
    by_contra! large
    have ub := fib_mono (show 10≤t by omega)
    change 55≤fib t at ub
    have sq : 3025≤fib t^2 := by simpa only [pow_two] using Nat.mul_le_mul ub ub
    omega
  have sm : fib s ∈ ordinary := by interval_cases s <;> decide
  have tm : fib t ∈ companions := by interval_cases t <;> decide
  have parity : fib s%2=1 ∨ fib t%2=1 := by
    rcases hodd with ⟨j,hj⟩ | ⟨j,hj⟩ <;> omega
  subst n
  apply List.mem_flatMap.mpr
  refine ⟨fib s,sm,List.mem_map.mpr ⟨fib t,?_,rfl⟩⟩
  apply List.mem_filter.mpr
  exact ⟨tm,by simpa using parity⟩

theorem bounded_four {x : ℕ} (hx : x<1500) (h : ∀ i, i<4 → Eligible (x+i)) :
    x=2 ∨ x=3 ∨ x=4 ∨ x=9 ∨ x=25 ∨ x=169 ∨ x=441 := by
  have hit (i : ℕ) (hi : i<4) := eligible_member (h i hi) (by omega)
  have h0 : x ∈ finiteEligible := hit 0 (by decide)
  have h1 := hit 1 (by decide)
  have h2 := hit 2 (by decide)
  have h3 := hit 3 (by decide)
  have hfour : four x = true := by simp [four,h0,h1,h2,h3]
  have classify : ∀ y ∈ finiteEligible.filter four,
      y=2 ∨ y=3 ∨ y=4 ∨ y=9 ∨ y=25 ∨ y=169 ∨ y=441 := by decide
  exact classify x (List.mem_filter.mpr ⟨h0,hfour⟩)

#print axioms eligible_four_table
#print axioms bounded_four
end A154258.Five
