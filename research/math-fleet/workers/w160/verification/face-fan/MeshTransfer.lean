import ClosedMesh
import TenSigned

/-! Transfer the original sparse-half predicate across a finite donor mesh.
Every row of every matrix is in the existing W160TenSigned signed-cover
convention. The triangulation coverage premise is an independent obligation. -/
namespace W160MeshTransfer

open W160TenPacket W160TenMeaning W160TenCover W160Subdivision W160TenSigned
open scoped BigOperators

theorem good_of_mesh {D : Type*} [Fintype D]
    (src : Array ℕ) (donor : D → Array ℕ) (keep : D → Prop) (e : V ≃ V)
    (hrel : ∀ x y, rel (e x) (e y) ↔ rel x y)
    (den : D → ℕ) (C : D → V → V → ℤ) (pos : ∀ d, 0 < den d)
    (matrix : ∀ d i, (∑ k, C d i k) = (den d : ℤ) ∧ ∀ x : V,
      (∑ k : V, C d i k * (digit (donor d)[k.val]! x.val : ℤ)) =
        (den d : ℤ) * (digit src[i.val]! (e x).val : ℤ))
    (mesh : ∀ b : V → ℝ, (∀ i, 0 < b i) → (∑ i, b i) = 1 →
      ∃ d, ∀ k, 0 ≤ ∑ i, b i * (C d i k : ℝ))
    (sep : ∀ d, ¬keep d → ∃ k, (∀ i, C d i k ≤ 0) ∧ ∃ i, C d i k < 0)
    (certified : ∀ d, keep d → Good (donor d)) : Good src := by
  intro w hw
  obtain ⟨a, ha, h1, hcoord⟩ := hw
  have hex (d : D) (hd : ¬keep d) :
      ∃ k, (∀ i, (C d i k : ℝ) ≤ 0) ∧ ∃ i, (C d i k : ℝ) < 0 := by
    obtain ⟨k, hle, i, hlt⟩ := sep d hd
    exact ⟨k, fun i => by exact_mod_cast hle i, i, by exact_mod_cast hlt⟩
  obtain ⟨d, hd, hrows⟩ := W160ClosedMesh.selected
    (fun d k i => (C d i k : ℝ)) keep mesh hex a ha
  exact transfer_at (donor d) e hrel (certified d hd) w
    (signed_cover (donor d) src e (den d) (pos d) (C d) (matrix d)
      a w h1 hcoord hrows)

/-- Different donor cells may use different automorphisms. The interior
coverage can come from a joint exclusion across several transformed meshes,
including positive proper subcells of the original simplices. -/
theorem good_of_positive {D : Type*} [Fintype D]
    (src : Array ℕ) (donor : D → Array ℕ) (e : D → V ≃ V)
    (hrel : ∀ d x y, rel (e d x) (e d y) ↔ rel x y)
    (den : D → ℕ) (C : D → V → V → ℤ) (pos : ∀ d, 0 < den d)
    (matrix : ∀ d i, (∑ k, C d i k) = (den d : ℤ) ∧ ∀ x : V,
      (∑ k : V, C d i k * (digit (donor d)[k.val]! x.val : ℤ)) =
        (den d : ℤ) * (digit src[i.val]! (e d x).val : ℤ))
    (cover : ∀ b : V → ℝ, (∀ i, 0 < b i) → (∑ i, b i) = 1 →
      ∃ d, ∀ k, 0 ≤ ∑ i, b i * (C d i k : ℝ))
    (certified : ∀ d, Good (donor d)) : Good src := by
  intro w hw
  obtain ⟨a, ha, h1, hcoord⟩ := hw
  obtain ⟨d, hrows⟩ := W160ClosedMesh.boundary (fun d k i => (C d i k : ℝ)) cover a ha
  exact transfer_at (donor d) (e d) (hrel d) (certified d) w
    (signed_cover (donor d) src (e d) (den d) (pos d) (C d) (matrix d)
      a w h1 hcoord hrows)

end W160MeshTransfer
