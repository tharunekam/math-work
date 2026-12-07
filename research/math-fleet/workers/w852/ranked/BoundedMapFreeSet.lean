import IndexedMapPresentation
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Aleph

/-! Free subsets for set maps with any infinite bound on their outgoing degrees,
when the cofinality of the target cardinal exceeds the successor of that bound. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- A locally μ-bounded set mapping on a well-order admits a free subset of size
at least κ if the cofinality of κ is greater than the successor of μ. -/
theorem free_set_of_bounded_map {V : Type} [LinearOrder V] [WellFoundedLT V]
    (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (large : κ ≤ #V)
    (cof : Order.succ μ < κ.ord.cof) (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  classical
  let J := μ.ord.ToType
  let C := (Order.succ μ).ord.ToType
  have sizeJ : #J = μ := by simp [J]
  have sizeC : #C = Order.succ μ := by simp [C]
  letI : Infinite J := Cardinal.aleph0_le_mk_iff.mp (by rwa [sizeJ])
  have positive : μ ≠ 0 := ((Cardinal.aleph0_pos).trans_le infinite).ne'
  have larger : μ < Order.succ μ := Order.lt_succ μ
  have Cnonempty : Nonempty C := Cardinal.mk_ne_zero_iff.mp
    (by rw [sizeC]; exact (bot_le.trans_lt larger).ne')
  let e (x : V) : F x ↪ J := ((Cardinal.le_def (F x) J).mp (by rw [sizeJ]; exact small x)).some
  have avoid (g : J → C) : ∃ c : C, ∀ j, c ≠ g j := by
    by_contra! no
    have surj : Function.Surjective g := fun c => by
      obtain ⟨j, eq⟩ := no c
      exact ⟨j, eq.symm⟩
    have bound := Cardinal.mk_le_of_surjective surj
    rw [sizeC, sizeJ] at bound
    exact larger.not_ge bound
  have minimum (P : V → Prop) (nonempty : ∃ x, P x) :
      ∃ x, P x ∧ ∀ y, P y → ¬ y < x :=
    wellFounded_lt.has_min {x | P x} nonempty
  obtain ⟨color, proper⟩ := color_locally_injected_map (fun a b : V => a < b)
    wellFounded_lt lt_trichotomy minimum (fun x y => y ∈ F x)
    (fun x y => e x y) (fun x _ _ eq => (e x).injective eq) Cnonempty.some avoid
  have palette : #(C × List J) = Order.succ μ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_list_eq_mk, sizeC, sizeJ]
    exact Cardinal.mul_eq_left (infinite.trans larger.le) larger.le positive
  have kinf : ℵ₀ ≤ κ := infinite.trans (larger.le.trans (cof.le.trans (Cardinal.cof_ord_le κ)))
  obtain ⟨c, hc⟩ := Cardinal.infinite_pigeonhole_card color κ large kinf (by rwa [palette])
  refine ⟨color ⁻¹' {c}, hc, ?_⟩
  intro x hx y hy ne h
  change color x = c at hx
  change color y = c at hy
  exact proper x y ne h (hx.trans hy.symm)

end OrdinalRay

#print axioms OrdinalRay.free_set_of_bounded_map
