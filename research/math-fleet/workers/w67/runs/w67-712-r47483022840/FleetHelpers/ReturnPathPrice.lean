import Mathlib

namespace FleetHelpers.ReturnPathPrice

theorem either_charge {x y ga gd : ℝ} (hx : max ga gd < x * y)
    (ha : x * y ≤ ga ∨ x * y ≤ gd) : False := by
  rcases ha with ha | hd
  · exact (not_lt_of_ge (le_trans ha (le_max_left _ _))) hx
  · exact (not_lt_of_ge (le_trans hd (le_max_right _ _))) hx

theorem selected_return_cost {a d w b alpha beta value : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : value = a*d*(alpha*w) ∨ value = a*d*(beta*b)) :
    a*d*min (alpha*w) (beta*b) ≤ value := by
  rcases h with h | h
  · rw [h]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg ha hd)
  · rw [h]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg ha hd)

theorem charge_injective {E F : Type*} [DecidableEq F] (edges : Finset E) (faces : Finset F)
    (assignment : E ↪ F) (price : E → ℝ) (mass : F → ℝ)
    (hm : edges.map assignment ⊆ faces)
    (hp : ∀ e ∈ edges, price e ≤ mass (assignment e))
    (hn : ∀ f ∈ faces, 0 ≤ mass f) : edges.sum price ≤ faces.sum mass := by
  calc
    edges.sum price ≤ edges.sum (fun e => mass (assignment e)) := Finset.sum_le_sum hp
    _ = (edges.map assignment).sum mass := by simp
    _ ≤ faces.sum mass := Finset.sum_le_sum_of_subset_of_nonneg hm (by
      intro f hf _
      exact hn f hf)

theorem directional_double {x y m : ℝ} (hx : x ≤ m) (hy : y ≤ m) :
    x+y ≤ 2*m := by linarith

theorem stationary_replacement {alpha beta maa mab za zb da db : ℝ}
    (ha : 8*maa=4*zb-2*za-3*db) (hb : 8*mab=4*za-2*zb-3*da) :
    8*(alpha*maa+beta*mab) =
      alpha*(4*zb-2*za-3*db)+beta*(4*za-2*zb-3*da) := by
  rw [← ha, ← hb]
  ring

end FleetHelpers.ReturnPathPrice
