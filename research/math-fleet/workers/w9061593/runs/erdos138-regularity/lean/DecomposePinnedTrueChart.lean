import AnchoredTrueRowDifferences
import PinOriginalChartHeight

open scoped BigOperators
open Finset Classical E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- On one positive family of original rows with one actual reference height,
the original function equals its true vertical chart plus a horizontal term
and one function omitting each horizontal coordinate. The omitted-coordinate
identities hold on the whole ambient space. -/
theorem decompose_pinned_true_chart {G Z V : Type*} [Fintype G] [AddCommGroup G]
    [Fintype Z] [AddCommGroup Z] [AddCommGroup V] {m : ℕ}
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V)
    (B : Finset (Fin m → G)) (U : (Fin m → G) → Finset Z)
    (g : (Fin m → G) → Z → V) (o : Fin m → G) {β : ℝ} (bp : 0≤β)
    (mass : β*B.card ≤ ∑ h ∈ B, ((U h).card:ℝ))
    (corners : ∀ h ∈ B, ∀ z ∈ U h, ∀ J, (corner o h J,z) ∈ A)
    (rows : ∀ h ∈ B, ∀ z ∈ U h, ∀ y ∈ U h, g h (z-y)=
      mixed (fun w => F w z) o h-mixed (fun w => F w y) o h) :
    ∃ (y : Z) (D : Finset (Fin m → G)) (base : (Fin m → G) → V)
      (faces : Fin m → (Fin m → G) → Z → V),
      D ⊆ B ∧ β^2*B.card ≤ Fintype.card Z * ∑ h ∈ D, ((U h).card:ℝ) ∧
      (∀ i w t z, faces i (Function.update w i t) z=faces i w z) ∧
      (∀ h ∈ D, y ∈ U h ∧ ∀ J, (corner o h J,y) ∈ A) ∧
      ∀ h ∈ D, ∀ z ∈ U h, (∀ J, (corner o h J,z) ∈ A) ∧
        F (o+h) z=g h (z-y)+base (o+h)+∑ i, faces i (o+h) z := by
  classical
  obtain ⟨y,size⟩ := pin_original_chart_height B U bp mass
  let D := B.filter (fun h => y ∈ U h)
  let base (w : Fin m → G) := OMA.MixedDifferenceFaces.mixed F o w y
  let faces (i : Fin m) (w : Fin m → G) (z : Z) := OMA.MixedDifferenceFaces.face F o w z i
  refine ⟨y,D,base,faces,filter_subset _ _,size,?_,?_,?_⟩
  · intro i w t z
    exact OMA.MixedDifferenceFaces.face_independent F o w z i t
  · intro h hh
    obtain ⟨hb,hy⟩ := mem_filter.mp hh
    exact ⟨hy,corners h hb y hy⟩
  · intro h hh z hz
    obtain ⟨hb,hy⟩ := mem_filter.mp hh
    refine ⟨corners h hb z hz,?_⟩
    have eq := rows h hb z hz y hy
    rw [mixed_eq_original_faces,mixed_eq_original_faces] at eq
    have top : OMA.MixedDifferenceFaces.mixed F o (o+h) z=g h (z-y)+base (o+h) := by
      dsimp only [base]
      rw [eq]
      abel
    exact (OMA.MixedDifferenceFaces.value_eq_mixed_add_faces F o (o+h) z).trans (congrArg
      (fun v : V => v+∑ i, faces i (o+h) z) top)

end E138Regularity.PhysicalProbeSampling
