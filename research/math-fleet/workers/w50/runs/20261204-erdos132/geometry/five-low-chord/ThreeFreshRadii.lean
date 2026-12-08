import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

namespace Erdos132.ThreeFreshRadii

def spoke (N t b : ℝ) : ℝ := 4 + N*t^2 - 2*b*t

theorem shared_difference {N M r s a b c d : ℝ}
    (h₁ : spoke N r a = spoke M s c) (h₂ : spoke N r b = spoke M s d) :
    (a-b)*r = (c-d)*s := by
  unfold spoke at h₁ h₂
  linear_combination (h₂-h₁)/2

theorem distinct_norm_coefficient {N M r s u v : ℝ}
    (hv : v ≠ 0) (h : u*r=v*s) (hne : N*r^2 ≠ M*s^2) :
    N*v^2-M*u^2 ≠ 0 := by
  intro e
  apply hne
  have z : (N*r^2-M*s^2)*v^2=0 := by
    linear_combination r^2*e + M*(u*r+v*s)*h
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (pow_ne_zero _ hv))

theorem recover_radius {N M r s a c u v : ℝ} (hr : r ≠ 0)
    (linear : u*r=v*s) (match₁ : spoke N r a = spoke M s c)
    (coeff : N*v^2-M*u^2 ≠ 0) :
    r = 2*(a*v^2-c*u*v)/(N*v^2-M*u^2) := by
  unfold spoke at match₁
  apply (eq_div_iff coeff).2
  have z : (r*(N*v^2-M*u^2)-2*(a*v^2-c*u*v))*r=0 := by
    linear_combination v^2*match₁ + (2*c*v-M*(u*r+v*s))*linear
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right hr)

theorem three_triples_in_five {α : Type*} [DecidableEq α]
    (S A B C : Finset α) (s : S.card ≤ 5)
    (ha : A ⊆ S) (hb : B ⊆ S) (hc : C ⊆ S)
    (a : A.card = 3) (b : B.card = 3) (c : C.card = 3) :
    2 ≤ (A ∩ B).card ∨ 2 ≤ (A ∩ C).card ∨ 2 ≤ (B ∩ C).card := by
  have inc : ((A ∪ B) ∪ C) ⊆ S :=
    Finset.union_subset (Finset.union_subset ha hb) hc
  have bound := Finset.card_le_card inc
  have u := Finset.card_union_add_card_inter A B
  have v := Finset.card_union_add_card_inter (A ∪ B) C
  have h : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [h] at v
  have w := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  omega

#print axioms shared_difference
#print axioms distinct_norm_coefficient
#print axioms recover_radius
#print axioms three_triples_in_five
end Erdos132.ThreeFreshRadii
