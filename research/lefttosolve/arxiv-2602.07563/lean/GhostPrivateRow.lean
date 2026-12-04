import PartialNesting
import GhostCloneCost
import GhostSwitch

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostPrivateRow

variable {K R C : Type*}

def extendRows (r : K ↪ R) : Option K ↪ Option R where
  toFun := Option.map r
  inj' := by
    rintro (_|i) (_|j) h <;> simp_all

def extendCols (c : K ↪ C) (b : C) (hb : ∀ i, c i ≠ b) : Option K ↪ C where
  toFun := fun i => i.elim b c
  inj' := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (hb _ h.symm).elim
    · exact (hb _ h).elim
    · exact congrArg some (c.injective h)

private theorem isSomeAt (r : K ↪ Option R) (j : K) (hj : r j = none)
    (i : {i : K // i ≠ j}) : ∃ y, r i.val = some y := by
  cases e : r i.val with
  | some y => exact ⟨y,rfl⟩
  | none => exact (i.property (r.injective (e.trans hj.symm))).elim

def removeRows (r : K ↪ Option R) (j : K) (hj : r j = none) :
    {i : K // i ≠ j} ↪ R where
  toFun := fun i => (isSomeAt r j hj i).choose
  inj' := by
    intro a b h
    exact Subtype.ext (r.injective ((isSomeAt r j hj a).choose_spec.trans
      ((congrArg some h).trans (isSomeAt r j hj b).choose_spec.symm)))

theorem fillRemoved (r : K ↪ Option R) (j : K) (hj : r j = none) (i : {i : K // i ≠ j}) :
    r i.val = some (removeRows r j hj i) := (isSomeAt r j hj i).choose_spec

def removeCols (c : K ↪ C) (j : K) : {i : K // i≠j} ↪ C :=
  (⟨Subtype.val,Subtype.val_injective⟩ : {i : K // i≠j} ↪ K).trans c

theorem avoidsRemoved (c : K ↪ C) (j : K) (i : {i : K // i≠j}) :
    removeCols c j i ≠ c j := fun h => i.property (c.injective h)

theorem extendScore [Fintype K] (r : K ↪ R) (c : K ↪ C) (b : C) (hb : ∀ i, c i ≠ b)
    (w : R → C → ℝ) :
    (∑ i, (extendRows r i).elim 0 (fun a => w a (extendCols c b hb i))) =
      ∑ i, w (r i) (c i) := by
  rw [Fintype.sum_option]
  change 0 + (∑ i, w (r i) (c i)) = _
  exact zero_add _

theorem removeScore [Fintype K] [DecidableEq K] (r : K ↪ Option R) (c : K ↪ C) (j : K)
    (hj : r j=none) (w : R → C → ℝ) :
    (∑ i, (r i).elim 0 (fun a => w a (c i))) =
      ∑ i : {i : K // i≠j}, w (removeRows r j hj i) (removeCols c j i) := by
  classical
  let f (i : K) := (r i).elim 0 (fun a => w a (c i))
  let E : Option {i : K // i ≠ j} ≃ K :=
    { toFun := fun i => i.elim j Subtype.val
      invFun := fun i => if h : i=j then none else some ⟨i,h⟩
      left_inv := by
        rintro (_|i)
        · simp
        · simp [i.property]
      right_inv := by
        intro i
        by_cases h : i=j <;> simp [h] }
  have ht := Equiv.sum_comp E f
  rw [Fintype.sum_option] at ht
  have hzero : f (E none) = 0 := by change (r j).elim 0 _ = 0; rw [hj]; rfl
  rw [hzero,zero_add] at ht
  calc
    _ = ∑ i : {i : K // i≠j}, f i := ht.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change (r i.val).elim 0 (fun a => w a (c i.val)) = w _ (c i.val)
      rw [fillRemoved r j hj i]; rfl

theorem oldRows (r : K ↪ R) :
    Set.range (extendRows r) = insert none (some '' Set.range r) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨r j,⟨j,rfl⟩,rfl⟩
  · rintro (rfl | ⟨_,⟨i,rfl⟩,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

end WastlundGhostPrivateRow
