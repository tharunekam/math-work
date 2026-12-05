import W390LinkThree
import W390SharpLink

/-! The upper and lower bounds in the link language of the registered reduction. -/

namespace W390SharpLink

open W390LinkVC

def edgeBit (a b c : Vertex) : Fin 2 := if triple a b c ∈ witness then 1 else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem witness_law : CleanLaw edgeBit := by
  change ∀ a b c d : Vertex, W390SplitLink.Legal
    ((edgeBit a b c : ℕ) + edgeBit a b d + edgeBit a c d + edgeBit b c d)
  unfold W390SplitLink.Legal
  decide +kernel

theorem witness_symmetric : ∀ x y : Vertex, link edgeBit 0 x y = link edgeBit 0 y x := by
  decide +kernel

theorem attained : Shattered (link edgeBit 0) columns := by
  intro T hT
  have member : T ∈ (Finset.univ : Finset Vertex).image (fun r => linkTrace witness 0 r columns) := by
    rw [trace_family]
    exact Finset.mem_powerset.mpr hT
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp member
  refine ⟨r, ?_⟩
  intro v hv
  have eqv : triple 0 r v ∈ witness ↔ v ∈ T := by
    rw [← hr]
    simp only [linkTrace, Finset.mem_filter, hv, true_and]
  by_cases he : triple 0 r v ∈ witness
  · simp [link, edgeBit, he, eqv.mp he]
  · have hvT : v ∉ T := fun h => he (eqv.mpr h)
    simp [link, edgeBit, he, hvT]

/-- This clean hypergraph's pivot link has VC dimension exactly three. -/
theorem sharp : columns.card = 3 ∧ Shattered (link edgeBit 0) columns ∧
    ∀ S : Finset Vertex, Shattered (link edgeBit 0) S → S.card ≤ 3 := by
  refine ⟨by decide +kernel, attained, ?_⟩
  intro S sh
  by_contra! h
  exact W390LinkThree.unshattered witness_law 0 witness_symmetric (show 4 ≤ S.card by omega) sh

end W390SharpLink
