import OriginalSpatialBoxProjection

namespace E138Regularity.PhysicalProbeSampling
open Finset

def originalSpatialCycle {K : Type*} (v : Fin 3 → K) : Fin 3 → K := ![v 1,v 2,v 0]
def originalSpatialUncycle {K : Type*} (v : Fin 3 → K) : Fin 3 → K := ![v 2,v 0,v 1]

@[simp] theorem original_spatial_uncycle_cycle {K : Type*} (v : Fin 3 → K) :
    originalSpatialUncycle (originalSpatialCycle v)=v := by funext i; fin_cases i <;> rfl

@[simp] theorem original_spatial_cycle_uncycle {K : Type*} (v : Fin 3 → K) :
    originalSpatialCycle (originalSpatialUncycle v)=v := by funext i; fin_cases i <;> rfl

@[simp] theorem original_spatial_uncycle_thrice {K : Type*} (v : Fin 3 → K) :
    originalSpatialUncycle (originalSpatialUncycle (originalSpatialUncycle v))=v := by
  funext i; fin_cases i <;> rfl

def OriginalPhysicalSpatialBox.enlargeDomain {p B : ℕ} [Fact p.Prime] {A T : Set (Fin 3 → ZMod p)}
    {d : ℝ} (C : OriginalPhysicalSpatialBox p B A d) (h : A ⊆ T) : OriginalPhysicalSpatialBox p B T d :=
  { C with actual := fun u hu => h (C.actual u hu) }

/-- Cyclically relabel a genuine three-dimensional rectangle, preserving
its marks, physical common step, and its density in the original prime. -/
theorem rotate_original_physical_spatial_box {p B : ℕ} [Fact p.Prime]
    {A : Set (Fin 3 → ZMod p)} {d : ℝ} (C : OriginalPhysicalSpatialBox p B A d) :
    Nonempty (OriginalPhysicalSpatialBox p B {v | originalSpatialUncycle v ∈ A} d) := by
  classical
  let Y := (Fin (C.len 1) × Fin (C.len 2)) × Fin (C.len 0)
  let rotate : ((Fin (C.len 0) × Fin (C.len 1)) × Fin (C.len 2)) ≃ Y :=
    { toFun := fun z => ((z.1.2,z.2),z.1.1)
      invFun := fun z => ((z.2,z.1.1),z.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := (originalSpatialTripleEquiv C.len).trans rotate
  let S := C.marks.map e.toEmbedding
  have total : Fintype.card ((i : Fin 3) → Fin (C.len i))=C.len 1*C.len 2*C.len 0 :=
    (Fintype.card_congr e).trans (by simp [Y,Fintype.card_prod])
  apply spatial_box_of_original_triples C.positive C.width (C.shape 1) (C.shape 2) (C.shape 0)
    (C.base 1) (C.base 2) (C.base 0) C.step C.nonzero C.drift S
    (by simpa only [S,Finset.card_map,total] using C.mass)
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
  change originalSpatialUncycle _ ∈ A
  have same : originalSpatialUncycle
      (![C.base 1+(u 1).val • C.step,C.base 2+(u 2).val • C.step,C.base 0+(u 0).val • C.step] : Fin 3 → ZMod p)=
      (fun i => C.base i+(u i).val • C.step) := by
    funext i; fin_cases i <;> rfl
  exact same.symm ▸ C.actual u hu

end E138Regularity.PhysicalProbeSampling
