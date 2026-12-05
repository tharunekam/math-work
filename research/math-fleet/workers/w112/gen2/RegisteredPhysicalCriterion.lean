import PhysicalSpanningRows
import RegisteredDualTreeCriterion

/-! The single residual assertion uses only an actual nonapex row restriction
of the simplicial boundary on selected physical faces. -/
namespace W112.RegisteredPhysicalCriterion

open OMA.S_mo_364725 W112.DualShape
open W112.RegisteredDualTreeCriterion
open W112.PhysicalSpanningRows (BasisAt)

variable {m n p : ℕ} {X : Family m}

theorem candidate_iff_projected_rows (a : Fin m) (T : DualCandidates X (p+1)) :
    Acyclic (registered T.val) ↔ BasisAt a (registered T.val) p := by
  apply W112.PhysicalSpanningRows.acyclic_iff_basisAt a (registered_complex T.property.1)
  · intro r pos small
    exact Finset.mem_erase.mpr ⟨(Finset.card_pos.mp pos).ne_empty,T.property.2.2.1 r small⟩
  · intro r hr
    exact T.property.2.2.2 r (Finset.mem_erase.mp hr).2

theorem extension_iff_projected_rows (dim : m=n+(p+1)+2) (hn : 0<n)
    (cx : IsComplex X) (dx : HasDim X n) (vx : ∀ v : Fin m, {v}∈X) (a : Fin m) :
    (∃ Y : Family m, X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s∈Y) ↔
      ∃ T : DualCandidates X (p+1), BasisAt a (registered T.val) p := by
  rw [extension_iff_dual_tree dim hn (by omega) cx dx vx]
  constructor
  · rintro ⟨T,h⟩
    exact ⟨T,(candidate_iff_projected_rows a T).mp h⟩
  · rintro ⟨T,h⟩
    exact ⟨T,(candidate_iff_projected_rows a T).mpr h⟩

/-- For every original and every choice of apex the square physical column
basis can be selected from the allowed dual chambers. -/
def PhysicalColumnSelection : Prop :=
  ∀ (n m p : ℕ) (X : Family m), 0<n → m=n+(p+1)+2 → IsComplex X → HasDim X n →
    (∀ v : Fin m, {v}∈X) → Acyclic X → ∀ a : Fin m,
      ∃ T : DualCandidates X (p+1), BasisAt a (registered T.val) p

theorem root_iff_physical_rows : (type_of% @OMA.S_mo_364725.main) ↔ PhysicalColumnSelection := by
  constructor
  · intro root n m p X hn dim cx dx vx ax a
    exact (extension_iff_projected_rows dim hn cx dx vx a).mp (root n m X hn cx dx vx ax)
  · intro select n m X hn cx dx vx ax
    by_cases small : m≤n+3
    · exact OMA.R_mo_364725_R2.small_codimension_extension small hn cx dx ax
    let p := m-(n+3)
    have dim : m=n+(p+1)+2 := by dsimp [p];omega
    let a : Fin m := ⟨0,by omega⟩
    exact (extension_iff_projected_rows dim hn cx dx vx a).mpr (select n m p X hn dim cx dx vx ax a)

end W112.RegisteredPhysicalCriterion
