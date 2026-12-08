import RecoverActualCompletedGridVertex

namespace E138Regularity.Higher
open Finset

/-- Distinct selected original block/index pairs stay distinct after the
common frozen vertex shift, across the whole active grid. -/
theorem original_positive_grid_embedding {p K n : ℕ} [Fact p.Prime]
    (kp : 0<K) (a q : ZMod p) (nz : q≠0) (b : Fin n → ZMod p) (v : Fin (n+1) → Bool)
    (J : Finset (Fin (p/K))) :
    Function.Injective (fun z : ↥J × Fin K =>
      originalPhysicalWindowStart (a+q*((z.1.val.val*K:ℕ):ZMod p)) b v+q*(z.2.val:ZMod p)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ equal
  let e := complete_cyclic_grid_with_tail kp (originalPhysicalWindowStart a b v) q nz
  have h := congrArg e.symm equal
  change (complete_cyclic_grid_with_tail kp (originalPhysicalWindowStart a b v) q nz).symm
      (originalPhysicalWindowStart (a+q*((i.val.val*K:ℕ):ZMod p)) b v+q*(x.val:ZMod p))=
    (complete_cyclic_grid_with_tail kp (originalPhysicalWindowStart a b v) q nz).symm
      (originalPhysicalWindowStart (a+q*((j.val.val*K:ℕ):ZMod p)) b v+q*(y.val:ZMod p)) at h
  rw [complete_grid_recovers_actual_vertex,complete_grid_recovers_actual_vertex] at h
  have block := congrArg (fun t : (b : Fin (p/K+1)) × Fin (completeGridSlotLength p K b) => t.1.val) h
  have localIndex := congrArg (fun t : (b : Fin (p/K+1)) × Fin (completeGridSlotLength p K b) => t.2.val) h
  exact Prod.ext (Subtype.ext (Fin.ext block)) (Fin.ext localIndex)

end E138Regularity.Higher
