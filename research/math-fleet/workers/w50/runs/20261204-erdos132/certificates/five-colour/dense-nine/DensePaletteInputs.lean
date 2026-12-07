module
prelude
public import CoverageCatalogue
public import CoverageCore
public section

namespace Erdos132.Coverage.DensePaletteInputs
open Erdos132.Coverage.Catalogue

/-- A physical ordinary subgraph may omit any one of the four abstract colours. -/
@[expose] def omits (n code : Nat) : Prop :=
  ∃ c : Fin 4, ∀ i j : Fin n, i<j → packed n code i j ≠ c

instance (n code : Nat) : Decidable (omits n code) := by unfold omits; infer_instance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

@[expose] def ordinary4 : List Nat := [1,2,3,4,5,7,9,10,11,12,13,15,17,20]

theorem level4 : ∀ i : Fin 21,
    omits 4 (codes (⟨1+i.val,by omega⟩ : Id)) ↔ (1+i.val) ∈ ordinary4 := by
  decide +kernel

@[expose] def ordinary5 : List Nat := [255,256,257,260,261,268,269,270,271,272,273,322,323,336,337,375,376,377,379,383,385]

theorem level5 : ∀ i : Fin 269,
    omits 5 (codes (⟨255+i.val,by omega⟩ : Id)) ↔ (255+i.val) ∈ ordinary5 := by
  decide +kernel

@[expose] def ordinary6 : List Nat := [5359,5364,5370,5373,5420,5445,5453]

theorem level6 : ∀ i : Fin 111,
    omits 6 (codes (⟨5359+i.val,by omega⟩ : Id)) ↔ (5359+i.val) ∈ ordinary6 := by
  decide +kernel

@[expose] def ordinary7 : List Nat := [5471,5483]

theorem level7 : ∀ i : Fin 36,
    omits 7 (codes (⟨5471+i.val,by omega⟩ : Id)) ↔ (5471+i.val) ∈ ordinary7 := by
  decide +kernel

@[expose] def ordinary8 : List Nat := []

theorem level8 : ∀ i : Fin 14,
    omits 8 (codes (⟨5507+i.val,by omega⟩ : Id)) ↔ (5507+i.val) ∈ ordinary8 := by
  decide +kernel

end Erdos132.Coverage.DensePaletteInputs
#print axioms Erdos132.Coverage.DensePaletteInputs.level4
#print axioms Erdos132.Coverage.DensePaletteInputs.level5
#print axioms Erdos132.Coverage.DensePaletteInputs.level6
#print axioms Erdos132.Coverage.DensePaletteInputs.level7
#print axioms Erdos132.Coverage.DensePaletteInputs.level8
