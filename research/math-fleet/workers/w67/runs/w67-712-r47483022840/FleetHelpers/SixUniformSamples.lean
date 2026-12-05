import FleetHelpers.IncompleteAveraging
import FleetHelpers.SixColorMasks
import Mathlib.Algebra.BigOperators.Fin

namespace FleetHelpers.SixUniformSamples

open Finset FleetHelpers.IncompletePattern FleetHelpers.IncompleteAveraging FleetHelpers.SixColorMasks
abbrev C := Fin 6
noncomputable def weight (_ : C) : ℝ := 1/6

def count (p : C → C → C → Bool) : Nat :=
  ∑ i,∑ j,∑ k,bit (p i j k)

theorem scaling (p : C → C → C → Bool) : 216*score p weight = (count p:ℝ) := by
  simp only [count,score,Nat.cast_sum,mul_sum,weight]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun k _ => by ring

private theorem six_sum (f : Nat → Nat) :
    (∑ i : C,f i.val) = (labels.map f).sum := by
  have expand : labels = [0,1,2,3,4,5] := by decide +kernel
  simp [Fin.sum_univ_succ,expand]

private theorem filter_size (p : Nat → Bool) (l : List Nat) :
    (l.map (fun i => bit (p i))).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases h : p a <;> simp [h,bit,Nat.add_comm]

private theorem term_sum (p : Nat → Bool) :
    (∑ i : C,bit (p i.val)) = (labels.filter p).length :=
  (six_sum (fun i => bit (p i))).trans (filter_size p labels)

theorem count_word (m : Nat) :
    count (fun i j k => allowed m i.val j.val k.val) = orderedEdges m := by
  unfold count orderedEdges
  simp only [term_sum]
  have mid (i : Nat) :
      (∑ j : C, (labels.filter (allowed m i j.val)).length) =
        (labels.map fun j => (labels.filter (allowed m i j)).length).sum :=
    six_sum (fun j=> (labels.filter (allowed m i j)).length)
  simp only [mid]
  exact six_sum (fun i=>(labels.map fun j=>(labels.filter (allowed m i j)).length).sum)

theorem balanced_of (p : C → C → C → Bool) (m : Nat)
    (direction : ∀ i j : C,SixColorMasks.out m i.val j.val = p i i j)
    (degree : ∀ i : C,IncompleteAveraging.out p weight i=1/3) : balanced m=true := by
  apply List.all_eq_true.mpr
  intro i hi
  let a : C := ⟨i,List.mem_range.mp hi⟩
  have deg : (∑ j : C,bit (p a a j) : Nat) = 2 := by
    have e : ((∑ j : C,bit (p a a j) : Nat):ℝ) = 6*IncompleteAveraging.out p weight a := by
      simp only [Nat.cast_sum,IncompleteAveraging.out,weight,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have er : ((∑ j : C,bit (p a a j) : Nat):ℝ)=2 := by rw [e,degree]; norm_num
    exact_mod_cast er
  have same : (labels.filter (SixColorMasks.out m i)).length = 2 := calc
    _ = ∑ j : C,bit (SixColorMasks.out m a.val j.val) := (term_sum _).symm
    _ = _ := by simp only [direction,deg]
  simpa using same

theorem safe_of (m : Nat) (h : FourFree (fun i j k : C => allowed m i.val j.val k.val)) :
    safe m=true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro k hk
  cases a : allowed m i j k
  · simp
  · simp only [Bool.not_true,Bool.false_or]
    apply List.all_eq_true.mpr
    intro l hl
    have yes := h ⟨i,List.mem_range.mp hi⟩ ⟨j,List.mem_range.mp hj⟩
      ⟨k,List.mem_range.mp hk⟩ ⟨l,List.mem_range.mp hl⟩
    change (allowed m i j k && allowed m i j l && allowed m i k l && allowed m j k l) = false at yes
    cases z₁ : allowed m i j l <;> cases z₂ : allowed m i k l <;> cases z₃ : allowed m j k l <;> simp_all

/-- For two Boolean tensors inclusion of every ordered face and equality
of their total counts force exact equality. -/
theorem equal_of_count (p q : C → C → C → Bool)
    (sub : ∀ i j k,p i j k=true → q i j k=true) (size : count p=count q) :
    p=q := by
  let diff (i j k : C) := (bit (q i j k):ℤ)-(bit (p i j k):ℤ)
  have nn (i j k : C) : 0 ≤ diff i j k := by
    have weak := sub i j k
    cases a : p i j k <;> cases b : q i j k <;> simp_all [diff,bit]
  have zero : (∑ i,∑ j,∑ k,diff i j k)=0 := by
    have s := congrArg (fun x : Nat => (x:ℤ)) size
    simp only [count,Nat.cast_sum] at s
    simp only [diff,sum_sub_distrib,s,sub_self]
  funext i j k
  have a := single_le_sum (f := diff i j) (fun a _ => nn i j a) (mem_univ k)
  have b := single_le_sum (f := fun j => ∑ k,diff i j k)
    (fun j _ => sum_nonneg fun k _ => nn i j k) (mem_univ j)
  have c := single_le_sum (f := fun i => ∑ j,∑ k,diff i j k)
    (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => nn i j k) (mem_univ i)
  have z := le_antisymm ((a.trans b).trans (c.trans zero.le)) (nn i j k)
  cases e : p i j k <;> cases f : q i j k <;> simp_all [diff,bit]

#print axioms scaling
#print axioms balanced_of
#print axioms equal_of_count
end FleetHelpers.SixUniformSamples
