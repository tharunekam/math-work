module
prelude
public import W868Draft.CoverSearchSound

@[expose] public section
namespace W868.CoverSearch

universe u v

/-- The attachment count is fixed, and only attachments costing at least
four are retained. The pool describes the proper colourings still available. -/
def CountSafe {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget m : Nat) : Prop :=
  ∀ xs : List A, xs.length = m → (∀ s ∈ xs, 4 ≤ cost s) → (xs.map cost).sum ≤ budget →
    ∃ c, pool c ∧ ∀ s ∈ xs, ¬ blocks s c

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

private theorem remove_cheap {A : Type v} {C : Type u} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} (xs : List A)
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s) :
    ∃ ys : List A, (ys.map cost).sum ≤ (xs.map cost).sum ∧ (∀ s ∈ ys, 4 ≤ cost s) ∧
      ∀ c, pool c → (∀ s ∈ ys, ¬blocks s c) → ∀ s ∈ xs, ¬blocks s c := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,fun _ h => False.elim (List.not_mem_nil h),fun _ _ h => h⟩
  | cons s xs ih =>
    obtain ⟨ys,fits,floor,restore⟩ := ih
    by_cases large : 4 ≤ cost s
    · refine ⟨s :: ys,?_,?_,?_⟩
      · exact Nat.add_le_add_left fits (cost s)
      · intro a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact large
        · exact floor a tail
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact clear _ List.mem_cons_self
        · exact restore c hc (fun t ht => clear t (List.mem_cons_of_mem _ ht)) a tail
    · refine ⟨ys,?_,floor,?_⟩
      · simp only [List.map_cons,List.sum_cons]
        omega
      · intro c hc clear a h
        rcases List.mem_cons.mp h with rfl | tail
        · exact fun hit => large (price _ c hc hit)
        · exact restore c hc clear a tail

theorem safe_of_counts {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget : Nat}
    (price : ∀ s c, pool c → blocks s c → 4 ≤ cost s)
    (checked : ∀ m, 4*m ≤ budget → CountSafe cost blocks pool budget m) :
    SafePool cost blocks pool budget := by
  intro xs fits
  obtain ⟨ys,cheaper,floor,restore⟩ := remove_cheap xs price
  have small := Nat.le_trans cheaper fits
  obtain ⟨c,inPool,clear⟩ := checked ys.length (Nat.le_trans (floor_sum ys floor) small) ys rfl floor small
  exact ⟨c,inPool,restore c inPool clear⟩

theorem counted_pivot {C : Type u} {A : Type v} {cost : A → Nat}
    {blocks : A → C → Prop} {pool : C → Prop} {budget m : Nat}
    (c : C) (inPool : pool c)
    (checked : ∀ s, blocks s c → 4 ≤ cost s → cost s + 4*m ≤ budget →
      CountSafe cost blocks (fun d => pool d ∧ ¬blocks s d) (budget-cost s) m) :
    CountSafe cost blocks pool budget (m+1) := by
  intro xs size floor fits
  by_cases clear : ∀ s ∈ xs, ¬ blocks s c
  · exact ⟨c,inPool,clear⟩
  · obtain ⟨s,fails⟩ := Classical.not_forall.mp clear
    have member : s ∈ xs := Classical.byContradiction (fun no => fails (fun h => False.elim (no h)))
    have blocked : blocks s c := Classical.byContradiction (fun no => fails (fun _ => no))
    have large := floor s member
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem member
    have kept : ∀ a ∈ pre ++ post, 4 ≤ cost a := by
      intro a alive
      rcases List.mem_append.mp alive with front | back
      · exact floor _ (List.mem_append_left _ front)
      · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ back))
    have length : (pre ++ post).length = m := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    have rest := floor_sum (pre ++ post) kept
    rw [length] at rest
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits rest
    have available : cost s + 4*m ≤ budget := by omega
    have smaller : ((pre ++ post).map cost).sum ≤ budget - cost s := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool',miss⟩,other⟩ := checked s blocked large available (pre++post) length kept smaller
    refine ⟨d,inPool',?_⟩
    intro a ha
    rcases List.mem_append.mp ha with front | tail
    · exact other _ (List.mem_append_left _ front)
    · rcases List.mem_cons.mp tail with rfl | back
      · exact miss
      · exact other _ (List.mem_append_right _ back)

end W868.CoverSearch

#print axioms W868.CoverSearch.safe_of_counts
#print axioms W868.CoverSearch.counted_pivot
