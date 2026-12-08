import RegisteredTenFour
import DoubleVerticalZero
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (all_certificates)
theorem registered_ten_zero {n : Nat} (sides : n=60 ∨ (90≤n ∧ n%6=0)) : ConstrainedExcluded n 10 := by
  have large : 30≤n := by rcases sides with rfl|⟨h,_⟩ <;> omega
  intro F pack total each _
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have nw : c .nw=2 := all_double_zero sides pack total each false false
  have ne : c .ne=2 := all_double_zero sides pack total each false true
  have sw : c .sw=2 := all_double_zero sides pack total each true false
  have se : c .se=2 := all_double_zero sides pack total each true true
  have budget : c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤H.card := actual_perimeter n H
  have a : ¬(c .north=0 ∧ c .west=0) :=
    fun h=>contradictory_corner large pack each all_certificates false false nw sw ne h.2 h.1
  have b : ¬(c .north=0 ∧ c .east=0) :=
    fun h=>contradictory_corner large pack each all_certificates false true ne se nw h.2 h.1
  have d : ¬(c .south=0 ∧ c .west=0) :=
    fun h=>contradictory_corner large pack each all_certificates true false sw nw se h.2 h.1
  have e : ¬(c .south=0 ∧ c .east=0) :=
    fun h=>contradictory_corner large pack each all_certificates true true se ne sw h.2 h.1
  change H.card=10 at total
  have alternate : (c .west=0 ∧ c .east=0) ∨ (c .north=0 ∧ c .south=0) := by omega
  rcases alternate with ⟨west,east⟩|⟨north,south⟩
  · exact no_clear_vertical_zero sides pack total each west east
  · obtain ⟨size,lower,_⟩ := transposed_counts large F
    exact no_clear_vertical_zero sides (transpose_packing pack) (size.trans total)
      (fun s t=>(lower s t).symm ▸ each t s)
      ((transposed_strip large F false).trans north) ((transposed_strip large F true).trans south)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.registered_ten_zero
