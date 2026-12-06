import FleetHelpers.ElevenHoleTransfer

/-! Arithmetic combination of the finite sixteen-colour census endpoints. -/

namespace FleetHelpers.SixteenUniformScore

open Finset FleetHelpers.ElevenHoleTransfer

/-- A fourteen-vertex ordinary bound of 217 implies the sixteen-vertex
bound of 333 after both integral deletion roundings. -/
theorem cap16_of_cap14 {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (S : Finset V)
    (uniform : ∀ e ∈ H, e.card = 3) (size : S.card = 16)
    (cap14 : ∀ U ⊆ S, U.card = 14 → (induced H U).card ≤ 217) :
    (induced H S).card ≤ 333 := by
  have sub15 (T : Finset V) (sub : T ⊆ S) (card : T.card = 15) :
      (induced H T).card ≤ 271 := by
    have h := deletion_bound H T uniform 217 (fun x hx =>
      cap14 _ ((erase_subset x T).trans sub) (by rw [card_erase_of_mem hx,card]))
    rw [card] at h
    omega
  have h := deletion_bound H S uniform 271 (fun x hx =>
    sub15 _ (erase_subset x S) (by rw [card_erase_of_mem hx,size]))
  rw [size] at h
  omega

theorem capacity (d : Fin 16 → ℕ) (E A h : ℕ) (arcs : ∑ i, d i = A)
    (partition : E + (∑ i, (d i).choose 2) + h = 560) :
    E + 5*A + h ≤ 800 := by
  have t : ∑ i, 5*d i ≤ ∑ i, ((d i).choose 2 + 15) :=
    sum_le_sum (fun i _ => fork_tangent (d i))
  rw [← Finset.mul_sum,arcs,Finset.sum_add_distrib] at t
  norm_num at t
  omega

/-- The two census residuals needed after the universal fork tangent and the
ordinary 335 classification. -/
theorem uniform_upper (d : Fin 16 → ℕ) (E A h : ℕ) (arcs : ∑ i, d i = A)
    (partition : E + (∑ i, (d i).choose 2) + h = 560) (maxE : E ≤ 335)
    (top : E = 335 → A ≤ 85)
    (cut334 : h ≤ 16 → 120-A ≤ 30 → E ≤ 333)
    (cut333 : E = 333 → 92 ≤ A → h ≤ 7 → False) :
    2*E + A ≤ 757 := by
  have cap := capacity d E A h arcs partition
  by_contra! over
  have lower : 333 ≤ E := by omega
  interval_cases E
  · apply cut333 rfl <;> omega
  · have e := cut334 (by omega) (by omega)
    omega
  · have a := top rfl
    omega

end FleetHelpers.SixteenUniformScore
