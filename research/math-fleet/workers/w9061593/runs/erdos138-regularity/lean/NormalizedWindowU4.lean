import EndpointWindowMeasure

namespace E138Regularity.Higher
open Finset
open scoped BigOperators ComplexConjugate
open Classical

/-- With normalized endpoints on the actual window, its relative
density enters with exponent eight. The conclusion uses the ordinary
physical U4 cube in the entire new cyclic host. -/
theorem normalized_window_forces_u4 {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (present : S.Nonempty) (f : G → ℂ) (bounded : ∀ x, ‖f x‖≤1)
    {α : ℝ} (pos : 0<α)
    (signal : α≤‖𝔼 e : (Fin 4 → S)×(Fin 4 → S),
      boxVertexProduct (fun (_ : Fin 4 → Bool) z => f (∑ i,z i))
        (fun i => (e.1 i).val) (fun i => (e.2 i).val)‖) :
    (((S.card:ℝ)/(Fintype.card G:ℝ))^8*α)^16 ≤
      32768*‖𝔼 x:G, 𝔼 h:Fin 4 → G, physicalCubeProduct (fun _ : Fin 4 → Bool => f) x h‖ := by
  let d : ℝ := (S.card:ℝ)/(Fintype.card G:ℝ)
  have dp : 0<d := div_pos (by exact_mod_cast Finset.card_pos.mpr present)
    (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G))
  apply localized_diagonal_forces_cyclic_u4 S f bounded (mul_pos (pow_pos dp 8) pos)
  rw [endpoint_window_measure S present,norm_mul]
  have scale : ‖((S.card:ℂ)/(Fintype.card G:ℂ))^8‖=d^8 := by
    simp [d,norm_pow,norm_div]
  rw [scale]
  exact mul_le_mul_of_nonneg_left signal (pow_nonneg dp.le _)

end E138Regularity.Higher
