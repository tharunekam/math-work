import FleetHelpers.TenDeletion
import FleetHelpers.RegisteredVertexLinks

namespace FleetHelpers.TenOrbit

open FleetHelpers.LinkCases FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks
open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

/-- Membership in one of the registered isomorphism classes at order `n`. -/
def represented (n : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∃ id : CaseID, (stage id).vertices = n ∧
    ∃ π : Equiv.Perm (Fin n), relabel π H = family n (stage id).base

private theorem stage_link_size (id : CaseID) :
    (stage id).need = TenDeletion.requiredLinkSize (stage id).vertices := by
  cases id <;> rfl

private theorem stage_lt_ten (id : CaseID) : (stage id).vertices < 10 := by
  cases id <;> decide

/-- The checked link table covers every permitted extension. Converting the
current class's recorded order to `n` makes the relabelings type-correct. -/
theorem represented_step {n : ℕ} (H : Finset (Finset (Fin (n+1)))) (v : Fin (n+1))
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4)
    (previous : represented n (eraseVertex v H 3))
    (count : (edgeLink v H).card = TenDeletion.requiredLinkSize n) :
    represented (n+1) H := by
  obtain ⟨id, hsize, π, hbase⟩ := previous
  subst n
  have hneed : (edgeLink v H).card = (stage id).need := count.trans (stage_link_size id).symm
  obtain ⟨row, hrow, σ, hσ⟩ :=
    RegisteredVertexLinks.classify_family id H v π hu hf hbase hneed
  obtain ⟨j, _, hj, htarget⟩ := LinkGeometry.next id row hrow
  refine ⟨j, hj, σ, ?_⟩
  rw [htarget]
  exact hσ

theorem not_represented_ten (H : Finset (Finset (Fin 10))) : ¬ represented 10 H := by
  rintro ⟨id, hsize, _, _⟩
  have hlt := stage_lt_ten id
  omega

end FleetHelpers.TenOrbit
