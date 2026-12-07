module
prelude
public import W868Draft.WeightedCoverCore

@[expose] public section
namespace W868.PositiveCover

open W868.CoverSearch

universe u v

private theorem floor_sum {A : Type v} {cost : A → Nat} (xs : List A)
    (floor : ∀ a ∈ xs, 4 ≤ cost a) : 4 * xs.length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have head := floor a List.mem_cons_self
    have tail := ih (fun s h => floor s (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem member_budget {A : Type v} {cost : A → Nat} {m budget : Nat}
    (xs : List A) (size : xs.length = m) (floor : ∀ a ∈ xs, 4 ≤ cost a)
    (fits : (xs.map cost).sum ≤ budget) {s : A} (inside : s ∈ xs) :
    cost s + 4*(m-1) ≤ budget := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
  have rest := floor_sum (cost:=cost) (pre++post) (by
    intro a h
    rcases List.mem_append.mp h with earlier | later
    · exact floor _ (List.mem_append_left _ earlier)
    · exact floor _ (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
  simp only [List.length_append,List.length_cons,List.map_append,List.map_cons,
    List.sum_append,List.sum_cons] at rest size fits
  omega

theorem constant_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (c : C) (valid : pool c)
    (clear : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget → blocks s c = false) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  refine ⟨c,valid,?_⟩
  intro s inside hit
  have empty := clear s (floor s inside) (member_budget xs size floor fits inside)
  exact Bool.false_ne_true (empty.symm.trans hit)

/-- A weight leaf with a signed per-attachment offset. All terms checked by
a concrete certificate are integer expressions and Boolean lookups. -/
theorem weighted_leaf {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Bool}
    {pool : C → Prop} {m budget : Nat} (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (scaleNonneg : 0 ≤ scale)
    (prices : ∀ s, 4 ≤ cost s → cost s + 4*(m-1) ≤ budget →
      (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (m : Int) < (mass colors : Int)) :
    CountSafe cost (fun s c => blocks s c = true) pool budget m := by
  intro xs size floor fits
  have exactExcess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int) := by
    rw [size]
    exact excess
  obtain ⟨c,belongs,clear⟩ := weighted_list xs colors valid scale offset budget scaleNonneg fits
    (fun s inside => prices s (floor s inside) (member_budget xs size floor fits inside)) exactExcess
  exact ⟨c,belongs,fun s inside h => Bool.false_ne_true ((clear s inside).symm.trans h)⟩

end W868.PositiveCover

#print axioms W868.PositiveCover.member_budget
#print axioms W868.PositiveCover.constant_leaf
#print axioms W868.PositiveCover.weighted_leaf
