import Mathlib

/-! Exact multiplication of signed squarefree subset sums on disjoint prime supports. -/

namespace Fleet687.Bonferroni

open Finset

/-- Multiply two support families by taking all unions of one subset from each family. -/
def joinFamilies {ι : Type*} [DecidableEq ι] (F G : Finset (Finset ι)) : Finset (Finset ι) :=
  (F ×ˢ G).image (fun pair => pair.1 ∪ pair.2)

/-- Evaluate the squarefree signed family at arbitrary real weights. -/
def familySum {ι : Type*} (F : Finset (Finset ι)) (v : ι → ℝ) : ℝ :=
  ∑ T ∈ F, ∏ i ∈ T, -v i

private theorem left_factor {ι : Type*} [DecidableEq ι] {A B P Q : Finset ι}
    (ha : A ⊆ P) (hb : B ⊆ Q) (sep : Disjoint P Q) : (A ∪ B) ∩ P = A := by
  ext i
  constructor
  · intro member
    rcases mem_inter.mp member with ⟨either, hp⟩
    rcases mem_union.mp either with present | other
    · exact present
    · exact (Finset.disjoint_left.mp sep hp (hb other)).elim
  · intro member
    exact mem_inter.mpr ⟨mem_union_left _ member, ha member⟩

/-- A union of one left and one right subset determines both factors. -/
theorem recover_join_factors {ι : Type*} [DecidableEq ι] {A B P Q : Finset ι}
    (ha : A ⊆ P) (hb : B ⊆ Q) (sep : Disjoint P Q) :
    (A ∪ B) ∩ P = A ∧ (A ∪ B) ∩ Q = B :=
  ⟨left_factor ha hb sep, by rw [union_comm]; exact left_factor hb ha sep.symm⟩

/-- Disjoint supports multiply without increasing any squarefree coefficient. -/
theorem familySum_join {ι : Type*} [DecidableEq ι] (F G : Finset (Finset ι))
    (P Q : Finset ι) (sep : Disjoint P Q)
    (insideF : ∀ A ∈ F, A ⊆ P) (insideG : ∀ B ∈ G, B ⊆ Q) (v : ι → ℝ) :
    familySum (joinFamilies F G) v = familySum F v * familySum G v := by
  classical
  have recover (pair : Finset ι × Finset ι) (h : pair ∈ F ×ˢ G) :
      (pair.1 ∪ pair.2) ∩ P = pair.1 ∧ (pair.1 ∪ pair.2) ∩ Q = pair.2 :=
    recover_join_factors (insideF _ (mem_product.mp h).1) (insideG _ (mem_product.mp h).2) sep
  unfold familySum joinFamilies
  rw [Finset.sum_image]
  · calc
      _ = ∑ pair ∈ F ×ˢ G, (∏ i ∈ pair.1, -v i) * (∏ i ∈ pair.2, -v i) := by
        apply sum_congr rfl
        intro pair h
        apply prod_union
        exact Finset.disjoint_left.mpr (fun i hi hj =>
          Finset.disjoint_left.mp sep (insideF _ (mem_product.mp h).1 hi)
            (insideG _ (mem_product.mp h).2 hj))
      _ = _ := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
  · intro left hl right hr same
    apply Prod.ext
    · exact (recover left hl).1.symm.trans
        ((congrArg (fun T => T ∩ P) same).trans (recover right hr).1)
    · exact (recover left hl).2.symm.trans
        ((congrArg (fun T => T ∩ Q) same).trans (recover right hr).2)

/-- On a Boolean incidence row, precisely the subsets contained in the hit
set survive, with coefficient of absolute value one. -/
theorem familySum_indicators {ι : Type*} [DecidableEq ι] (F : Finset (Finset ι))
    (hits : Finset ι) :
    familySum F (fun p => if p ∈ hits then 1 else 0) =
      ∑ T ∈ F, if T ⊆ hits then (-1 : ℝ)^T.card else 0 := by
  classical
  unfold familySum
  apply sum_congr rfl
  intro T _hT
  by_cases inside : T ⊆ hits
  · rw [if_pos inside]
    calc
      _ = ∏ _i ∈ T, (-1 : ℝ) := by
        apply prod_congr rfl
        intro i hi
        change -(if i ∈ hits then (1 : ℝ) else 0) = -1
        rw [if_pos (inside hi)]
      _ = _ := by simp
  · rw [if_neg inside]
    have missing : ∃ i ∈ T, i ∉ hits := by
      by_contra! all
      apply inside
      intro i hi
      exact all i hi
    obtain ⟨i, hi, out⟩ := missing
    exact Finset.prod_eq_zero hi (by simp [out])

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.recover_join_factors
#print axioms Fleet687.Bonferroni.familySum_join
#print axioms Fleet687.Bonferroni.familySum_indicators
