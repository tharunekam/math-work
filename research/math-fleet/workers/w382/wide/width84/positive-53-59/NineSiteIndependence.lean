import NineExtremalExamples

namespace Erdos142Interval90.NineSiteIndependence
open Erdos142Interval90.SparseMidpoint (Free clean)
open Erdos142Interval90.NineExteriorSites (seed)
open Erdos142Interval90.NineExtremalExamples (free_of_clean selectedCount)

/-- A 40-site witness for dropping each of the nine positive literals. -/
def exampleWithout : Nat → Nat
  | 0 => 1064951399819236953536123830
  | 2 => 1064373187758569265442478651
  | 4 => 1064373187924098650160916519
  | 5 => 1065562339821419693248791453
  | 84 => 1047931263582195300615717815
  | 85 => 1037794083592721065026116151
  | 86 => 1141732927156468485600287287
  | 88 => 756413149713478420896528567
  | 89 => 448304057053339229961454519
  | _ => 0

private theorem tested : ∀ i : Fin 90, seed.testBit i.val = true →
    let w := exampleWithout i.val
    clean 90 w = true ∧ selectedCount w = 40 ∧ w.testBit i.val = false ∧
      ∀ j : Fin 90, j.val ≠ i.val → seed.testBit j.val = true → w.testBit j.val = true := by
  decide +kernel

/-- Omitting any single positive literal strictly enlarges the family of free 40-site boards. -/
theorem each_essential {i : Nat} (hi : i < 90) (selected : seed.testBit i = true) :
    ∃ w : Nat, Free w.testBit 90 ∧ selectedCount w = 40 ∧ w.testBit i = false ∧
      ∀ j < 90, j ≠ i → seed.testBit j = true → w.testBit j = true := by
  obtain ⟨safe,card,absent,others⟩ := tested ⟨i,hi⟩ selected
  exact ⟨exampleWithout i,free_of_clean safe,card,absent,
    fun j hj ne on => others ⟨j,hj⟩ ne on⟩

end Erdos142Interval90.NineSiteIndependence
