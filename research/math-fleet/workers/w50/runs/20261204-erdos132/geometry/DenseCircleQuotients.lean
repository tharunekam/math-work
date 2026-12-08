import Mathlib

namespace Erdos132.DenseCircleQuotients

open scoped Pointwise
open Finset

section
variable {G : Type*} [CommGroup G] [DecidableEq G]

private def row (B : Finset G) (a : G) : Finset G :=
  B.image fun x => x / a

private def support (B : Finset G) (g : G) : Finset G :=
  B.filter fun x => x * g ∈ B

private theorem row_card (B : Finset G) (a : G) : (row B a).card = B.card := by
  apply Finset.card_image_of_injective
  intro x y h
  simpa using congrArg (fun t : G => t * a) h

private theorem row_sub {B : Finset G} {a : G} (ha : a ∈ B) : row B a ⊆ B / B := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_div.mpr ⟨x,hx,a,ha,rfl⟩

private theorem row_value {B : Finset G} {a t : G} (ht : t ∈ row B a) : t*a ∈ B := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  simpa using hx

/-- A quotient has more than half the original points available as its starting points. -/
theorem majority {B : Finset G} (small : 2*(B/B).card < 3*B.card) {g : G}
    (hg : g ∈ B/B) : B.card < 2*(support B g).card := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_div.mp hg
  have hunion : (row B a ∪ row B b).card ≤ (B/B).card :=
    Finset.card_le_card (Finset.union_subset (row_sub ha) (row_sub hb))
  have htotal := Finset.card_union_add_card_inter (row B a) (row B b)
  rw [row_card, row_card] at htotal
  have image_le : (row B a ∩ row B b).card ≤ (support B (a/b)).card := by
    apply Finset.card_le_card_of_injOn (fun t => t*b)
    · intro t ht
      obtain ⟨hta,htb⟩ := Finset.mem_inter.mp ht
      apply Finset.mem_filter.mpr
      refine ⟨row_value htb, ?_⟩
      have eqn : t*b*(a/b) = t*a := by
        calc
          _ = (t*a)*(b/b) := by simp only [div_eq_mul_inv]; ac_rfl
          _ = _ := by simp
      rw [eqn]
      exact row_value hta
    · intro t ht s hs h
      exact mul_right_cancel h
  omega

private theorem reverse_mem {B : Finset G} {g : G} (hg : g ∈ B/B) : g⁻¹ ∈ B/B := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_div.mp hg
  exact Finset.mem_div.mpr ⟨b,hb,a,ha,by simp [inv_div]⟩

theorem product_mem {B : Finset G} (small : 2*(B/B).card < 3*B.card) {u v : G}
    (hu : u ∈ B/B) (hv : v ∈ B/B) : u*v ∈ B/B := by
  have h₁ := majority small hu
  have h₂ := majority small (reverse_mem hv)
  have hsum := Finset.card_union_add_card_inter (support B u) (support B v⁻¹)
  have hbound : (support B u ∪ support B v⁻¹).card ≤ B.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hpos : 0 < (support B u ∩ support B v⁻¹).card := by omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨htu,htv⟩ := Finset.mem_inter.mp ht
  have ha : t*u ∈ B := (Finset.mem_filter.mp htu).2
  have hb : t*v⁻¹ ∈ B := (Finset.mem_filter.mp htv).2
  apply Finset.mem_div.mpr
  refine ⟨t*u,ha,t*v⁻¹,hb,?_⟩
  calc
    _ = (t/t)*(u*v) := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ac_rfl
    _ = _ := by simp

/-- The quotient set itself is a subgroup under a strict three-halves quotient bound. -/
def subgroup (B : Finset G) (small : 2*(B/B).card < 3*B.card) : Subgroup G where
  carrier := {g | g ∈ B/B}
  one_mem' := by
    have hpos : 0 < B.card := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_div.mpr ⟨a,ha,a,ha,by simp⟩
  mul_mem' := fun hx hy => product_mem small hx hy
  inv_mem' := fun hx => reverse_mem hx

theorem circle_subgroup {B : Finset G} (large : 16 ≤ B.card) (few : (B/B).card ≤ 17) :
    ∃ H : Subgroup G, ∀ g, g ∈ H ↔ g ∈ B/B := by
  exact ⟨subgroup B (by omega), fun _ => Iff.rfl⟩
end

/-- A unit-circle ratio giving a radius-length chord cannot have order dividing 16 or 17. -/
theorem excludes_radius {z : ℂ} (trace : z^2-z+1=0) : z^16 ≠ 1 ∧ z^17 ≠ 1 := by
  have h3 : z^3 = -1 := by linear_combination (z+1)*trace
  have h15 : z^15 = -1 := by
    rw [show 15=3*5 by decide, pow_mul, h3]
    norm_num
  have h18 : z^18 = 1 := by
    rw [show 18=3*6 by decide, pow_mul, h3]
    norm_num
  constructor
  · intro h
    have h' : -z=1 := by
      calc -z = z^15*z := by rw [h15]; ring
           _ = z^16 := by ring
           _ = 1 := h
    have hz : z = -1 := by linear_combination -h'
    rw [hz] at trace
    norm_num at trace
  · intro h
    have hz : z=1 := by
      calc z = z^17*z := by rw [h]; ring
           _ = z^18 := by ring
           _ = 1 := h18
    rw [hz] at trace
    norm_num at trace

#print axioms majority
#print axioms product_mem
#print axioms circle_subgroup
#print axioms excludes_radius
end Erdos132.DenseCircleQuotients
