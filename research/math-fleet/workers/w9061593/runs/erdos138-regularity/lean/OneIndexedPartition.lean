import Mathlib

/-! A complete zero-indexed AP partition of an ordinary interval can be
reindexed from one even when a positive first element is below its step.
First points are singleton cells. The total signed absolute discrepancy
cannot decrease, and all new short-cell mass is bounded explicitly. -/

namespace OMA.ProgressionPartitions
open Finset
open scoped BigOperators

def splitLength {ι:Type*} (n:ι→ℕ) : ι⊕ι→ℕ
  | .inl _=>1
  | .inr i=>n i

def splitBase {ι:Type*} (b:ι→ℕ) : ι⊕ι→ℕ
  | .inl i=>b i-1
  | .inr i=>b i

def splitStep {ι:Type*} (q:ι→ℕ) : ι⊕ι→ℕ
  | .inl _=>1
  | .inr i=>q i

private def joinIndex {ι:Type*} (n:ι→ℕ) :
    (Σ s,Fin (splitLength n s))→(Σ i,Fin (n i+1))
  | ⟨.inl i,_⟩=>⟨i,0⟩
  | ⟨.inr i,j⟩=>⟨i,j.succ⟩

private def splitIndex {ι:Type*} (n:ι→ℕ) :
    (Σ i,Fin (n i+1))→(Σ s,Fin (splitLength n s))
  | ⟨i,j⟩=>Fin.cases ⟨.inl i,0⟩ (fun t=>⟨.inr i,t⟩) j

def reindexEquiv {ι:Type*} (n:ι→ℕ) :
    (Σ s,Fin (splitLength n s)) ≃ (Σ i,Fin (n i+1)) where
  toFun := joinIndex n
  invFun := splitIndex n
  left_inv := by
    rintro ⟨s,j⟩
    cases s with
    | inl i =>
      have one : j=(0:Fin 1) := Subsingleton.elim _ _
      subst j
      rfl
    | inr i => rfl
  right_inv := by
    rintro ⟨i,j⟩
    exact Fin.cases (by rfl) (fun t=>by rfl) j

/-- All the new sites have ordinary start and positive step, and their
indices still cover each original site once. -/
theorem one_indexed_cover {ι:Type*} {M:ℕ} (b q n:ι→ℕ)
    (positive : ∀ i,0<q i) (starts : ∀ i,1≤b i)
    (cover : (Σ i,Fin (n i+1)) ≃ ↥(Icc 1 M))
    (site : ∀ i (j:Fin (n i+1)),(cover ⟨i,j⟩).val=b i+j.val*q i) :
    (∀ s,0<splitStep q s) ∧
    ∃ e : (Σ s,Fin (splitLength n s)) ≃ ↥(Icc 1 M),
      ∀ s (j:Fin (splitLength n s)),(e ⟨s,j⟩).val =
        splitBase b s+(j.val+1)*splitStep q s := by
  refine ⟨?_,(reindexEquiv n).trans cover,?_⟩
  · rintro (i|i)
    · exact Nat.zero_lt_one
    · exact positive i
  · rintro (i|i) j
    · have one : j=(0:Fin 1) := Subsingleton.elim _ _
      subst j
      change (cover ⟨i,(0:Fin (n i+1))⟩).val=b i-1+(0+1)*1
      rw [site]
      simp only [Fin.val_zero,zero_mul,add_zero]
      have h:=starts i
      omega
    · change (cover ⟨i,j.succ⟩).val=b i+(j.val+1)*q i
      exact site i j.succ

/-- Splitting off the first point preserves the total lower bound on
absolute discrepancy for any real weight on the true sites. -/
theorem splitting_preserves_absolute_mass {ι:Type*} [Fintype ι]
    (b q n:ι→ℕ) (starts:∀ i,1≤b i) (f:ℕ→ℝ) :
    (∑ i,|∑ j : Fin (n i+1), f (b i+j.val*q i)|) ≤
    ∑ s : ι⊕ι, |∑ j : Fin (splitLength n s),
      f (splitBase b s+(j.val+1)*splitStep q s)| := by
  classical
  rw [Fintype.sum_sum_type]
  calc
    _ ≤ ∑ i,(|f (b i)| + |∑ j : Fin (n i),f (b i+(j.val+1)*q i)|) := by
      apply sum_le_sum
      intro i _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,zero_mul,add_zero,Fin.val_succ]
      exact abs_add_le _ _
    _ = _ := by
      rw [sum_add_distrib]
      refine congrArg₂ (·+·) ?_ rfl
      apply sum_congr rfl
      intro i _
      change |f (b i)|=|∑ j : Fin 1,f (b i-1+(j.val+1)*1)|
      simp [Nat.sub_add_cancel (starts i)]

/-- Each former cell adds at most one short first point. A short tail
comes from an original cell shorter than L+1. -/
theorem splitting_short_mass {ι:Type*} [Fintype ι] (n:ι→ℕ) (L:ℝ) :
    (∑ s : ι⊕ι,if (splitLength n s:ℝ)<L then (splitLength n s:ℝ) else 0) ≤
      (Fintype.card ι:ℝ)+∑ i,if ((n i+1:ℕ):ℝ)<L+1 then ((n i+1:ℕ):ℝ) else 0 := by
  classical
  rw [Fintype.sum_sum_type]
  apply add_le_add
  · calc
      _ ≤ ∑ _i : ι,(1:ℝ) := by
        apply sum_le_sum
        intro i _
        change (if (1:ℝ)<L then 1 else 0)≤1
        split <;> norm_num
      _ = _ := by simp
  · apply sum_le_sum
    intro i _
    change (if (n i:ℝ)<L then (n i:ℝ) else 0)≤_
    by_cases h:(n i:ℝ)<L
    · have lifted : ((n i+1:ℕ):ℝ)<L+1 := by push_cast; linarith
      rw [if_pos h,if_pos lifted]
      exact_mod_cast Nat.le_succ (n i)
    · rw [if_neg h]
      split <;> positivity

end OMA.ProgressionPartitions
