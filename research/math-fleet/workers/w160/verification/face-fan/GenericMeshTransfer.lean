import MeshTransfer
import GenericMesh

namespace W160MeshTransfer
open W160TenPacket W160TenMeaning W160TenCover W160Subdivision W160TenSigned
open scoped BigOperators

/-- Different donor cells may use different automorphisms. The interior
coverage can come from a joint exclusion across several transformed meshes,
including positive proper subcells of the original simplices. -/
theorem good_of_generic {D H : Type*} [Fintype D] [Fintype H]
    (src : Array ℕ) (donor : D → Array ℕ) (e : D → V ≃ V)
    (hrel : ∀ d x y, rel (e d x) (e d y) ↔ rel x y)
    (den : D → ℕ) (C : D → V → V → ℤ) (pos : ∀ d, 0 < den d)
    (matrix : ∀ d i, (∑ k, C d i k) = (den d : ℤ) ∧ ∀ x : V,
      (∑ k : V, C d i k * (digit (donor d)[k.val]! x.val : ℤ)) =
        (den d : ℤ) * (digit src[i.val]! (e d x).val : ℤ))
    (N : H → V → ℝ) (proper : ∀ h, ∃ i, N h i ≠ 0)
    (cover : ∀ b : V → ℝ, (∀ i, 0 < b i) → (∑ i, b i) = 1 →
      (∀ h, W160ClosedMesh.row b (N h) ≠ 0) →
      ∃ d, ∀ k, 0 ≤ ∑ i, b i * (C d i k : ℝ))
    (certified : ∀ d, Good (donor d)) : Good src := by
  intro w hw
  obtain ⟨a, ha, h1, hcoord⟩ := hw
  obtain ⟨d, hrows⟩ := W160GenericMesh.boundary (fun d k i => (C d i k : ℝ)) N proper cover a ha
  exact transfer_at (donor d) (e d) (hrel d) (certified d) w
    (signed_cover (donor d) src (e d) (den d) (pos d) (C d) (matrix d)
      a w h1 hcoord hrows)

end W160MeshTransfer
