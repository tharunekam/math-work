import MarkedFourRoots
import NineSharpReduction

namespace Erdos132.NineMarkedEligibility

open Erdos132.PatternRestriction Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.MarkedFourRoots
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The concrete unordered-pair multiplicity in the physical induction is
the count of the same hue in the archived upper-triangular seven-site word. -/
private theorem seven_counts : ∀j : Fin 36,∀a : Fin 4,
    NineSharpReduction.count 7 (idx7 j) a =
      (colours 7 (codes (idx7 j)) 4).count a.val := by decide +kernel

private theorem six_counts : ∀j : Fin 111,∀a : Fin 4,
    NineSharpReduction.count 6 (idx6 j) a =
      (colours 6 (codes (idx6 j)) 4).count a.val := by decide +kernel

private theorem has_isolate : ∀j : Fin 36,∀a : Fin 4,
    (∃i : Fin 7,∀k,i≠k → label (packed 7 (codes (idx7 j))) i k≠a) ↔
      isolated 7 (codes (idx7 j)) a.val=true := by decide +kernel

theorem seven (j : Id) (lo : 5471≤j.val) (hi : j.val≤5506) (a : Fin 4)
    (few : NineSharpReduction.count 7 j a≤5)
    (zero : ∃i : Fin 7,∀k,i≠k → label (packed 7 (codes j)) i k≠a) :
    (j.val,a.val)∈highIDs ∨ (j.val,a.val)=(5493,3) := by
  let t : Fin 36 := ⟨j.val-5471,by omega⟩
  have eq : idx7 t=j := Fin.ext (by change 5471+(j.val-5471)=j.val; omega)
  rw [←eq] at few zero ⊢
  exact seven_eligible t a ((seven_counts t a) ▸ few) ((has_isolate t a).mp zero)

theorem six (j : Id) (lo : 5359≤j.val) (hi : j.val≤5469) (a : Fin 4)
    (few : NineSharpReduction.count 6 j a≤1) : (j.val,a.val)∈matchingIDs := by
  let t : Fin 111 := ⟨j.val-5359,by omega⟩
  have eq : idx6 t=j := Fin.ext (by change 5359+(j.val-5359)=j.val; omega)
  rw [←eq] at few ⊢
  exact six_eligible t a ((six_counts t a) ▸ few)

end Erdos132.NineMarkedEligibility
#print axioms Erdos132.NineMarkedEligibility.seven
#print axioms Erdos132.NineMarkedEligibility.six
