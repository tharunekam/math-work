module
prelude
public import FiniteAdditiveStaircase
public import Init.Omega

@[expose] public section
namespace Erdos41.FiniteAdditiveFractions

/-- The staircase already controls a uniform fraction at its first full scale. -/
theorem all_scales (N : Nat) (h : 35202141973725≤N) :
    N≤3962*(N/35202141973725*17769884893+1) := by omega

/-- Thirty copies suffice for one violation interval of at least 1/2048 of the row. -/
theorem thirty_scales (N : Nat) (h : 1056064259211750≤N) :
    N≤2048*(N/35202141973725*17769884893+1) := by omega

theorem finite_proportion (N q : Nat) (large : 35202141973725≤N)
    (scalar : N≤q*(N/35202141973725*17769884893+1)) (a : Nat → Nat)
    (up : ∀i j,0<i → i≤j → j≤N → a i≤a j)
    (inj : ∀i j,0<i → i≤N → 0<j → j≤N → a i=a j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,0<i ∧ i≤N ∧ a i=x)) :
    ∃i k,0<i ∧ i+k≤N ∧ N≤q*(k+1) ∧ ∀j,i≤j → j≤i+k → j^3<a j := by
  obtain ⟨i,ip,hi,run⟩ := FiniteAdditiveStaircase.finite_row N large a up inj unique
  exact ⟨i,_,ip,hi,scalar,run⟩

end Erdos41.FiniteAdditiveFractions
#print axioms Erdos41.FiniteAdditiveFractions.all_scales
#print axioms Erdos41.FiniteAdditiveFractions.thirty_scales
#print axioms Erdos41.FiniteAdditiveFractions.finite_proportion
