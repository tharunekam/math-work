import W57RelativeMaximal

open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

/-- Among relative triangle-free maximizers of unit contacts, this placement also
maximizes the number of diameter contacts if its original unit vectors are preserved. -/
def TriangleFreeLexMaximal (P : ι → ℂ) (D : ℝ) : Prop :=
  TriangleFreeMaximal P D ∧ ∀ Q, Feasible Q D → NoUnitTriangle Q → KeepsUnitVectors P Q →
    (pairsAt Q 1).card = (pairsAt P 1).card → (pairsAt Q D).card ≤ (pairsAt P D).card

theorem exists_triangleFreeLexMaximal {P : ι → ℂ} {D : ℝ} (hP : Feasible P D)
    (ht : NoUnitTriangle P) : ∃ Q, TriangleFreeLexMaximal Q D ∧ KeepsUnitVectors P Q := by
  classical
  obtain ⟨R, hR, hv⟩ := exists_triangleFreeMaximal hP ht
  let good (Q : ι → ℂ) := Feasible Q D ∧ NoUnitTriangle Q ∧ KeepsUnitVectors R Q ∧
    (pairsAt Q 1).card = (pairsAt R 1).card
  have hex : ∃ Q, good Q := ⟨R, hR.1, hR.2.1, fun _ _ _ => rfl, rfl⟩
  obtain ⟨Q, hQ, hmax⟩ := exists_max_choice good (fun Q => (pairsAt Q D).card)
    (Fintype.card (ι × ι)) hex (fun Q _ => Finset.card_le_univ _)
  refine ⟨Q, ⟨⟨hQ.1, hQ.2.1, ?_⟩, ?_⟩, hv.trans hQ.2.2.1⟩
  · intro T hf ht hw
    exact (hR.2.2 T hf ht (hQ.2.2.1.trans hw)).trans_eq hQ.2.2.2.symm
  · intro T hf ht hw heq
    exact hmax T ⟨hf, ht, hQ.2.2.1.trans hw, heq.trans hQ.2.2.2⟩

#print axioms exists_triangleFreeLexMaximal

end W57.ActiveConnectivity
