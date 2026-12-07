import Mathlib

namespace OMA.E138Counting

open Finset

private def vertexEquiv (s : ℕ) : (Fin s → Bool) ≃ Finset (Fin s) where
  toFun ω := univ.filter (fun i => ω i = true)
  invFun J i := decide (i ∈ J)
  left_inv ω := by
    funext i
    cases hi : ω i <;> simp [hi]
  right_inv J := by
    ext i
    simp

/-- Boolean vertices and subsets give the same unnormalized real Gowers cube. -/
theorem cube_vertex_transport {P s : ℕ} (F : Fin (P + 1) → ℝ) :
    (∑ x : ZMod (P + 1), ∑ h : Fin s → ZMod (P + 1),
      ∏ ω : Fin s → Bool, F (x + ∑ i, if ω i then h i else 0)) =
    ∑ x : Fin (P + 1), ∑ h : Fin s → Fin (P + 1),
      ∏ J : Finset (Fin s), F (x + ∑ i ∈ J, h i) := by
  classical
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro h _
  apply Fintype.prod_equiv (vertexEquiv s)
  intro ω
  congr 2
  change (∑ i, if ω i then h i else 0) =
    ∑ i ∈ univ.filter (fun i => ω i = true), h i
  rw [Finset.sum_filter]

end OMA.E138Counting
