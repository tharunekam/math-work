import GenericTranslation

namespace Erdos132.TranslationParameterBudget

open Finset Polynomial
open Erdos132.TranslationParabola (Plane law exceptions)
open Erdos132.GenericTranslation (displacements staticValues bad)
open Erdos132.TwoRingGeometry (spectrum)
open scoped Classical Polynomial

theorem collision_degree (u v : Plane) : (law u-law v).natDegree ≤ 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  have a : (2:ℕ) ≠ i := by omega
  have b : (1:ℕ) ≠ i := by omega
  have c : (0:ℕ) ≠ i := by omega
  simp only [law,coeff_sub,coeff_add,coeff_monomial,if_neg a,if_neg b,if_neg c,add_zero,sub_self]

theorem exclusion_degree (u : Plane) (c : ℝ) : (law u-C c).natDegree ≤ 4 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  have a : (4:ℕ) ≠ i := by omega
  have b : (2:ℕ) ≠ i := by omega
  have e : (1:ℕ) ≠ i := by omega
  have f : (0:ℕ) ≠ i := by omega
  have g : i ≠ 0 := by omega
  simp only [law,coeff_sub,coeff_add,coeff_monomial,coeff_C,if_neg a,if_neg b,if_neg e,if_neg f,if_neg g,add_zero,sub_zero]

private theorem roots_le (p : ℝ[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)

private theorem union_bound {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → Finset β)
    (q : ℕ) (h : ∀ x∈A, (f x).card≤q) : (A.biUnion f).card≤A.card*q := by
  calc
    _ ≤ ∑ x∈A, (f x).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _x∈A, q := Finset.sum_le_sum h
    _ = _ := by simp

theorem exception_card (V : Finset Plane) (D : Finset ℝ) :
    (exceptions V D).card ≤ V.card*(2*(V.card-1)+4*D.card) := by
  classical
  apply union_bound
  intro u hu
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · have cap := union_bound (V.erase u) (fun v => (law u-law v).roots.toFinset) 2
      (fun v _ => (roots_le _).trans (collision_degree u v))
    simpa only [card_erase_of_mem hu,Nat.mul_comm] using cap
  · have cap := union_bound D (fun c => (law u-C c).roots.toFinset) 4
      (fun c _ => (roots_le _).trans (exclusion_degree u c))
    simpa only [Nat.mul_comm] using cap

theorem bad_card (A B : Finset Plane) :
    (bad A B).card ≤ (displacements A B).card *
      (2*((displacements A B).card-1)+4*(staticValues A B).card) :=
  exception_card _ _

private theorem internal_spectrum_card (A : Finset Plane) : (spectrum A).card ≤ A.card*A.card := by
  classical
  have sub : A.offDiag ⊆ A×ˢA := by
    intro e h
    exact mem_product.mpr ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩
  calc
    _ ≤ A.offDiag.card := card_image_le
    _ ≤ (A×ˢA).card := card_le_card sub
    _ = _ := by simp

theorem input_bounds (A B : Finset Plane) :
    (displacements A B).card ≤ A.card*B.card ∧
      (staticValues A B).card ≤ 1+A.card*A.card+B.card*B.card := by
  classical
  constructor
  · rw [Erdos132.GenericTranslation.offset_image]
    exact card_image_le.trans (by simp)
  · let I := spectrum A ∪ spectrum B
    let J := I.image (fun d => d^2)
    change (insert 0 J).card ≤ _
    have insertBound := card_insert_le 0 J
    have imageBound : J.card ≤ I.card := card_image_le
    have unionBound : I.card ≤ (spectrum A).card+(spectrum B).card := card_union_le _ _
    have left := internal_spectrum_card A
    have right := internal_spectrum_card B
    omega

/-- Bound for the number of excluded real translations, expressed solely in
the cardinalities of the original templates. -/
theorem bad_card_by_size (A B : Finset Plane) :
    (bad A B).card ≤ (A.card*B.card)*
      (2*(A.card*B.card-1)+4*(1+A.card*A.card+B.card*B.card)) := by
  obtain ⟨offsets,values⟩ := input_bounds A B
  exact (bad_card A B).trans (Nat.mul_le_mul offsets (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right offsets 1)) (Nat.mul_le_mul_left 4 values)))

end Erdos132.TranslationParameterBudget
#print axioms Erdos132.TranslationParameterBudget.collision_degree
#print axioms Erdos132.TranslationParameterBudget.exclusion_degree
#print axioms Erdos132.TranslationParameterBudget.exception_card
#print axioms Erdos132.TranslationParameterBudget.bad_card
#print axioms Erdos132.TranslationParameterBudget.input_bounds
#print axioms Erdos132.TranslationParameterBudget.bad_card_by_size
