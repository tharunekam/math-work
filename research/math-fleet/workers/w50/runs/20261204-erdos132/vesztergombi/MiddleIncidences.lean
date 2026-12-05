import SecondDistanceCharge
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod

namespace Erdos132.MiddleIncidences

variable {α : Type*}

def countTo (R : α → α → Prop) [DecidableRel R] (S : Finset α) (x : α) : ℕ :=
  (S.filter (R x)).card

theorem reverse_sum (R : α → α → Prop) [DecidableRel R] (A B : Finset α) :
    (∑ a ∈ A, countTo R B a) = ∑ b ∈ B, countTo (fun x y => R y x) A b := by
  simp only [countTo, Finset.card_filter]
  exact Finset.sum_comm

theorem undirected_sum (R : α → α → Prop) [DecidableRel R]
    (symm : ∀ a b, R a b ↔ R b a) (A B : Finset α) :
    (∑ a ∈ A, countTo R B a) = ∑ b ∈ B, countTo R A b := by
  rw [reverse_sum R A B]
  apply Finset.sum_congr rfl
  intro b _
  unfold countTo
  congr 1
  ext a
  simp only [Finset.mem_filter, symm a b]

variable [DecidableEq α]

theorem arcs_le_degree_sum (R : α → α → Prop) [DecidableRel R] (S : Finset α) :
    (S.offDiag.filter (fun p => R p.1 p.2)).card ≤ ∑ x ∈ S, countTo R S x := by
  have sub : S.offDiag.filter (fun p => R p.1 p.2) ⊆
      (S.product S).filter (fun p => R p.1 p.2) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy, hR⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hR⟩
  apply (Finset.card_le_card sub).trans
  simp only [countTo, Finset.card_filter, Finset.sum_product, le_refl]

/-- On a bipartition into outer and inner sites, all global counting identities
follow from symmetry. The remaining inputs are entirely local geometric bounds. -/
theorem planar_count (R M : α → α → Prop) [DecidableRel R] [DecidableRel M]
    (symm : ∀ a b, R a b ↔ R b a) (O I : Finset α) (disjoint : Disjoint O I)
    (inner_two : ∀ v ∈ I, countTo R O v = 2)
    (no_inner_edge : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y)
    (bounds : ∀ v ∈ O, countTo R O v ≤ 4 ∧ countTo R I v ≤ 2 ∧
      (countTo R O v = 3 → countTo R I v ≤ 1) ∧
      (countTo R O v = 4 → countTo R I v = 0) ∧
      countTo R O v ≤ countTo M O v + 2 ∧
      countTo M O v + countTo (fun x y => M y x) O v ≤ 2 ∧
      (0 < countTo (fun x y => M y x) O v → countTo R I v = 0)) :
    ((O ∪ I).offDiag.filter (fun p => R p.1 p.2)).card ≤ 3 * (O ∪ I).card := by
  classical
  have cross : (∑ v ∈ O, countTo R I v) = 2 * I.card := by
    rw [undirected_sum R symm O I, Finset.sum_congr rfl inner_two]
    simp [Nat.mul_comm]
  have degree (v : α) : countTo R (O ∪ I) v = countTo R O v + countTo R I v := by
    unfold countTo
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have no_deg (v : α) (hv : v ∈ I) : countTo R I v = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun {_} hy => no_inner_edge v hv _ hy))
  have inner_total : (∑ v ∈ I, countTo R (O ∪ I) v) = 2 * I.card := by
    calc _ = ∑ _v ∈ I, 2 := Finset.sum_congr rfl fun v hv => by
          rw [degree, inner_two v hv, no_deg v hv, Nat.add_zero]
      _ = _ := by simp [Nat.mul_comm]
  have total : (∑ v ∈ O ∪ I, countTo R (O ∪ I) v) =
      (∑ v ∈ O, countTo R O v) + 2 * (∑ v ∈ O, countTo R I v) := by
    rw [Finset.sum_union disjoint, inner_total]
    simp_rw [degree]
    rw [Finset.sum_add_distrib]
    omega
  have bound := Erdos132.SecondDistanceCharge.total_count O (countTo R O) (countTo R I)
    (countTo M O) (countTo (fun x y => M y x) O) bounds (reverse_sum M O O) cross total
  rw [Finset.card_union_of_disjoint disjoint]
  exact (arcs_le_degree_sum R (O ∪ I)).trans bound

#print axioms Erdos132.MiddleIncidences.planar_count
end Erdos132.MiddleIncidences
