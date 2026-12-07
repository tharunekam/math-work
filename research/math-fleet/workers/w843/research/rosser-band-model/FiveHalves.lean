import LowActualBudget
import LowPhysicalModulus

namespace Fleet687.Rosser.HornerBound

open Fleet687.Bonferroni Finset Nat

/-- For the explicit prime bands and the explicit integer site window,
the only finite calculation left in this theorem is the original fixed
table, independent of x. Every other sieve premise is discharged here. -/
theorem large_five_halves {x : ℕ} (hx : 2≤x) (large : 2^40≤x.log2+1)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    (Erdos687.Y x)^2 ≤ 4*(1024*wheelK)^2*x^5 := by
  obtain ⟨m,c,b,depth,lower,upper,rfl,base,top,grid⟩ := actual_grid (by omega : 0<x) large
  let w := 128*c*2^m
  let s := state x c m
  have positive : 0<c := by omega
  have sep := physical_blocks_disjoint positive x m
  have good : s.Valid := accumulated_valid 2 (block x c m) (halfOrder c m) (m+1) sep
  have actual := physical_low_carrier hx positive m
  have disjoint : Disjoint (highPrimes w x).toFinset s.carrier := by
    change Disjoint _ (state x c m).carrier
    rw [actual]
    exact low_high_disjoint _ _
  have carrier : (highPrimes w x).toFinset∪s.carrier=primesLE x := by
    change _∪(state x c m).carrier=_
    rw [actual]
    exact low_high_cover top
  have den : 1≤(realQ w x*(∏ p∈s.carrier,(1-primeWeight p)))^32*x := by
    change 1≤(realQ w x*(∏ p∈(state x c m).carrier,(1-primeWeight p)))^32*x
    rw [actual]
    apply actual_density_32 top
    omega
  exact Y_square_of_low_state base (by omega) (by unfold wheelK; positivity)
    s good disjoint carrier numbers (physical_low_sandwich positive x m)
    (physical_low_budget x c m lower) (physical_low_moduli x c m positive)
    (lowCap_level c m upper) grid den

/-- Uniform squared form of the polynomial upper estimate Y(x)=O(x^(5/2)).
The finite initial segment is absorbed by a genuine finite supremum of the
original Jacobsthal function; this introduces no analytic hypothesis. -/
theorem uniform_five_halves (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    ∃ C : ℕ, ∀ x : ℕ, 2≤x → (Erdos687.Y x)^2 ≤ C*x^5 := by
  classical
  let X : ℕ := 2^(2^40)
  let small := (Finset.range X).sup (fun n => (Erdos687.Y n)^2)
  let C := max small (4*(1024*wheelK)^2)
  refine ⟨C,fun x hx => ?_⟩
  by_cases enough : 2^40≤x.log2+1
  · exact (large_five_halves hx enough numbers).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  · have inside : x<X := (Nat.lt_log2_self (n:=x)).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : x.log2+1≤2^40))
    have first : (Erdos687.Y x)^2≤small := Finset.le_sup (f:=fun n => (Erdos687.Y n)^2) (Finset.mem_range.mpr inside)
    have nonzero : 0<x^5 := by positivity
    exact (first.trans (le_max_left _ _)).trans (by simpa using Nat.mul_le_mul_left C nonzero)

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.large_five_halves
#print axioms Fleet687.Rosser.HornerBound.uniform_five_halves
