module
public import DiameterChart
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public section

namespace Erdos132.DiameterArc
open Finset
open scoped Classical

/-- Ordered pairs at any subdiameter length in a configuration whose points
all have supporting charts and all attain its diameter. -/
theorem subdiameter_edges_of_charts (A : Finset Plane) (d D : ℝ)
    (small : d < D) (upper : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ D)
    (diam : ∀ y ∈ A, ∃ z ∈ A, dist y z = D)
    (charts : ∀ x ∈ A, ∃ f : Plane → Plane, Isometry f ∧ ∀ y ∈ A, (f x) 1 ≤ (f y) 1) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ 2 * A.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have pin (p : Plane × Plane) (hp : p ∈ E) : p.1 ∈ A :=
    (mem_offDiag.mp (mem_filter.mp hp).1).1
  calc
    E.card = ∑ x ∈ A, (E.filter (fun p => p.1 = x)).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (fun p hp => pin p hp)
    _ ≤ ∑ _x ∈ A, 2 := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (diameter_fiber_of_support_chart A x d D small upper (charts x hx))
      apply card_le_card_of_injOn Prod.snd
      · intro p hp
        obtain ⟨he,eq⟩ := mem_filter.mp hp
        obtain ⟨hpair,hd⟩ := mem_filter.mp he
        have hy := (mem_offDiag.mp hpair).2.1
        exact mem_filter.mpr ⟨hy,eq ▸ hd,diam _ hy⟩
      · intro p hp q hq h
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
    _ = 2 * A.card := by simp [Nat.mul_comm]

#print axioms subdiameter_edges_of_charts
end Erdos132.DiameterArc
