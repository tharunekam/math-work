module
prelude
public import PrefixOffsetBudget

@[expose] public section
namespace Erdos41.PrefixForbiddenContexts
open PrefixOffsetBudget

private noncomputable def one (P : Nat → Prop) : List Nat :=
  open Classical in if h : ∃ x,P x then [h.choose] else []

private theorem one_short (P : Nat → Prop) : (one P).length≤1 := by
  classical
  unfold one
  split <;> simp

private theorem one_contains (P : Nat → Prop) (uniq : ∀ r s,P r → P s → r=s)
    (x : Nat) (holds : P x) : x∈one P := by
  classical
  have some_ : ∃ r,P r := ⟨x,holds⟩
  rw [one,dif_pos some_]
  exact List.mem_singleton.mpr (uniq _ _ holds some_.choose_spec)

private noncomputable def collect {α : Type} (bad : α → Nat → Prop) : List α → List Nat
  | [] => []
  | c::cs => one (bad c) ++ collect bad cs

private theorem short {α : Type} (bad : α → Nat → Prop) (cs : List α) :
    (collect bad cs).length≤cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have h:=one_short (bad c)
    simp only [collect,List.length_append,List.length_cons]
    omega

private theorem contains {α : Type} (bad : α → Nat → Prop) (cs : List α)
    (uniq : ∀ c∈cs,∀ r s,bad c r → bad c s → r=s)
    (c : α) (hc : c∈cs) (x : Nat) (hit : bad c x) : x∈collect bad cs := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rcases List.mem_cons.mp hc with h|h
    · subst a
      exact List.mem_append_left _ (one_contains _ (uniq c (by simp)) x hit)
    · exact List.mem_append_right _ (ih (fun z hz => uniq z (List.mem_cons_of_mem a hz)) h)

/-- Each mixed context has one possible obstruction per sign of the
new index. Old-only contexts have only one orientation. The choice
is independent of whether the finite lists contain duplicate contexts. -/
theorem exists_offset {α β : Type} (mixed : List α) (old : List β)
    (left right : α → Nat → Prop) (only : β → Nat → Prop) (R : Nat)
    (size : 2*mixed.length+old.length≤R)
    (ul : ∀ c∈mixed,∀ r s,left c r → left c s → r=s)
    (ur : ∀ c∈mixed,∀ r s,right c r → right c s → r=s)
    (uo : ∀ c∈old,∀ r s,only c r → only c s → r=s) :
    ∃ t,t≤R ∧ (∀ c∈mixed,¬left c t ∧ ¬right c t) ∧ (∀ c∈old,¬only c t) := by
  let ls:=collect left mixed
  let rs:=collect right mixed
  let os:=collect only old
  have lengths : (ls++rs++os).length≤R := by
    have l:=short left mixed
    have r:=short right mixed
    have o:=short only old
    simp only [ls,rs,os,List.length_append]
    omega
  obtain ⟨t,small,free⟩:=available R _ lengths
  refine ⟨t,small,?_,?_⟩
  · intro c hc
    constructor
    · intro h
      exact free (List.mem_append_left _ (List.mem_append_left _ (contains _ _ ul c hc t h)))
    · intro h
      exact free (List.mem_append_left _ (List.mem_append_right _ (contains _ _ ur c hc t h)))
  · intro c hc h
    exact free (List.mem_append_right _ (contains _ _ uo c hc t h))

end Erdos41.PrefixForbiddenContexts
#print axioms Erdos41.PrefixForbiddenContexts.exists_offset
