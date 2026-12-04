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

def removeRows (r : K ↪ Option R) (j : K) (hj : r j = none) :
    {i : K // i≠j} ↪ R := by
  have hs (i : {i : K // i≠j}) : ∃ y, r i.val = some y := by
    cases e : r i.val with
    | some y => exact ⟨y,rfl⟩
    | none => exact (i.property (r.injective (e.trans hj.symm))).elim
  refine ⟨fun i => (hs i).choose,?_⟩
  intro a b h
  exact Subtype.ext (r.injective ((hs a).choose_spec.trans
    ((congrArg some h).trans (hs b).choose_spec.symm)))

theorem fillRemoved (r : K ↪ Option R) (j : K) (hj : r j=none) (i : {i : K // i≠j}) :
    r i.val=some (removeRows r j hj i) := by
  unfold removeRows
  exact Classical.choose_spec _

def removeCols (c : K ↪ C) (j : K) : {i : K // i≠j} ↪ C :=
  (⟨Subtype.val,Subtype.val_injective⟩ : {i : K // i≠j} ↪ K).trans c

theorem avoidsRemoved (c : K ↪ C) (j : K) (i : {i : K // i≠j}) :
    removeCols c j i ≠ c j := fun h => i.property (c.injective h)

theorem extendScore [Fintype K] (r : K ↪ R) (c : K ↪ C) (b : C) (hb : ∀ i, c i ≠ b)
    (w : R → C → ℝ) :
    (∑ i, (extendRows r i).elim 0 (fun a => w a (extendCols c b hb i))) =
      ∑ i, w (r i) (c i) := by
  rw [Fintype.sum_option]
  simp [extendRows,extendCols]

theorem removeScore [Fintype K] [DecidableEq K] (r : K ↪ Option R) (c : K ↪ C) (j : K)
    (hj : r j=none) (w : R → C → ℝ) :
    (∑ i, (r i).elim 0 (fun a => w a (c i))) =
      ∑ i : {i : K // i≠j}, w (removeRows r j hj i) (removeCols c j i) := by
  classical
  let f (i : K) := (r i).elim 0 (fun a => w a (c i))
  have hs := Fintype.sum_subtype_add_sum_subtype_compl (fun i : K => i=j) f
  have hz : (∑ i : {i : K // i=j}, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [f,i.property,hj]
  rw [hz,zero_add] at hs
  calc
    _ = ∑ i : {i : K // i≠j}, f i := hs.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [f,fillRemoved r j hj i,removeCols]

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
