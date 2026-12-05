import W34TwoLabelMoments
import W34GroupTest

/-! # Projecting the perfect signed ledger for two labels per coordinate -/

open scoped BigOperators
open W34GroupSigned W34GraphMoments W34TwoLabelMoments

namespace W34TwoLabelConstraint

variable {B C K : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]
  [AddCommGroup C] [DecidableEq C] [Field K]

noncomputable def twoLabels (x y : B → C) : Finset (B × C) := labels x ∪ labels y

omit [AddCommGroup B] [AddCommGroup C] in
theorem mem_labels_iff (x : B → C) (p : B × C) :
    p ∈ labels x ↔ p.2=x p.1 := by
  classical
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rfl
  · intro h
    exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

omit [AddCommGroup B] [AddCommGroup C] in
theorem sum_twoLabels {D : Type*} [AddCommMonoid D] (x y : B → C)
    (hxy : ∀ i, x i ≠ y i) (w : B × C → D) :
    (∑ a ∈ twoLabels x y, w a) = ∑ i : B, (w (i,x i)+w (i,y i)) := by
  classical
  have hdis : Disjoint (labels x) (labels y) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    apply hxy p.1
    exact ((mem_labels_iff x p).mp hp).symm.trans ((mem_labels_iff y p).mp hq)
  rw [twoLabels, Finset.sum_union hdis, sum_labels, sum_labels, Finset.sum_add_distrib]

def weight (l : C →+ K) (r : B) (n : ℕ) (p : B × C) : K :=
  if p.1=r then (l p.2)^n else 0

theorem sum_last_label (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (l : C →+ K) (r : B) (n : ℕ) (a b : B × C) :
    (∑ c ∈ twoLabels x y, weight l r n (a+b-c)) =
    pairEval (l (x (a.1+b.1-r))) (l (y (a.1+b.1-r))) (fun w => (l a.2+l b.2-w)^n) := by
  classical
  rw [sum_twoLabels x y hxy]
  change (∑ k : B, ((if a.1+b.1-k=r then (l (a.2+b.2-x k))^n else 0) +
    (if a.1+b.1-k=r then (l (a.2+b.2-y k))^n else 0))) = _
  simp [sub_iff_swap, Finset.sum_add_distrib, pairEval]

theorem triple_ledger (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (l : C →+ K) (r : B) (n : ℕ) :
    (∑ a ∈ twoLabels x y, ∑ b ∈ twoLabels x y, ∑ c ∈ twoLabels x y,
       weight l r n (a+b-c)) =
    ∑ i : B, ∑ j : B, tripleAt (l (x i)) (l (y i)) (l (x j)) (l (y j))
       (l (x (i+j-r))) (l (y (i+j-r))) n := by
  classical
  simp_rw [sum_last_label x y hxy]
  simp only [sum_twoLabels x y hxy, ← Finset.sum_add_distrib, tripleAt, pairEval]

theorem doubled_ledger (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (l : C →+ K) (r : B) (n : ℕ) :
    (∑ a ∈ twoLabels x y, ∑ b ∈ twoLabels x y, weight l r n (a+a-b)) =
    ∑ i : B, doubledAt (l (x i)) (l (y i)) (l (x (i+i-r))) (l (y (i+i-r))) n := by
  classical
  simp_rw [sum_last_label x y hxy]
  simp only [sum_twoLabels x y hxy, doubledAt, pairEval]

omit [AddCommGroup B] in
theorem sum_label_weight (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (l : C →+ K) (r : B) (n : ℕ) :
    (∑ a ∈ twoLabels x y, weight l r n a) = (l (x r))^n+(l (y r))^n := by
  classical
  rw [sum_twoLabels x y hxy]
  simp [weight, Finset.sum_add_distrib]

omit [AddCommGroup B] [DecidableEq C] in
theorem sum_univ_weight [Fintype C] (l : C →+ K) (r : B) (n : ℕ) :
    (∑ a : B × C, weight l r n a) = ∑ c : C, (l c)^n := by
  classical
  calc
    _ = ∑ i : B, ∑ c : C, if i=r then (l c)^n else 0 := Fintype.sum_prod_type _
    _ = ∑ i : B, if i=r then ∑ c : C, (l c)^n else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i=r <;> simp [h]
    _ = _ := by simp

theorem perfect_moment [Fintype C] (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (hB3 : IsB3 (twoLabels x y)) (hS : signedSupport (twoLabels x y) = Finset.univ)
    (l : C →+ K) (r : B) (n : ℕ) :
    fiberMoment (l ∘ x) (l ∘ y) r n = (2:ℤ) • (∑ c : C, (l c)^n) +
      ((2*((twoLabels x y).card:ℤ)-2:ℤ):K) * ((l (x r))^n+(l (y r))^n) := by
  classical
  have h := W34GroupTest.perfect_test hB3 hS (weight l r n)
  rw [triple_ledger x y hxy, doubled_ledger x y hxy,
    sum_univ_weight, sum_label_weight x y hxy] at h
  simpa only [fiberMoment, Function.comp_apply, zsmul_eq_mul] using h

theorem projected_pair_eq_or_swap [Fintype C] (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (hB3 : IsB3 (twoLabels x y)) (hS : signedSupport (twoLabels x y) = Finset.univ)
    (l : C →+ K) (hd : Function.Bijective (fun i : B => i+i))
    (hκ : ((2*((twoLabels x y).card:ℤ)-2:ℤ):K) ≠ 0) (h2 : (2:K) ≠ 0) (r r' : B) :
    (l (x r)=l (x r') ∧ l (y r)=l (y r')) ∨
    (l (x r)=l (y r') ∧ l (y r)=l (x r')) := by
  refine pair_profile_constant (l ∘ x) (l ∘ y) hd _
    ((2:ℤ) • (∑ c : C, (l c)^1)) ((2:ℤ) • (∑ c : C, (l c)^2)) hκ h2 ?_ ?_ r r'
  · intro i
    simpa only [pow_one, Function.comp_apply] using perfect_moment x y hxy hB3 hS l i 1
  · intro i
    simpa only [Function.comp_apply] using perfect_moment x y hxy hB3 hS l i 2

end W34TwoLabelConstraint
