module
prelude
public import Init

@[expose] public section
namespace W868.CoverSearch

universe u v

/-- The indicated pool contains a colouring that survives every allowed
list of attachments within the edge budget. -/
def SafePool {C : Type u} {A : Type v} (cost : A → Nat) (blocks : A → C → Prop)
    (pool : C → Prop) (budget : Nat) : Prop :=
  ∀ xs : List A, (xs.map cost).sum ≤ budget → ∃ c, pool c ∧ ∀ s ∈ xs, ¬blocks s c

/-- A node chooses a proper colouring still compatible with all previously
accounted-for attachments. Every attachment that blocks this colouring
leads to a cheaper remaining instance. A dominating replacement may
remove additional colourings while charging a smaller cost. -/
theorem pivot {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (replace : A → A)
    (price : ∀ s, blocks s c → cost s ≤ budget → cost (replace s) ≤ cost s)
    (stronger : ∀ s, blocks s c → cost s ≤ budget → ∀ t, blocks s t → blocks (replace s) t)
    (branches : ∀ s, blocks s c → cost s ≤ budget →
      SafePool cost blocks (fun t => pool t ∧ ¬blocks (replace s) t) (budget-cost (replace s))) :
    SafePool cost blocks pool budget := by
  intro xs fits
  by_cases clean : ∀ s ∈ xs, ¬blocks s c
  · exact ⟨c,member,clean⟩
  · obtain ⟨s,proof⟩ := Classical.not_forall.mp clean
    have inside : s ∈ xs := Classical.byContradiction (fun no => proof (fun h => False.elim (no h)))
    have hit : blocks s c := Classical.byContradiction (fun no => proof (fun _ => no))
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem inside
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at fits
    have affordable : cost s ≤ budget := by omega
    have cheaper := price s hit affordable
    have left : ((pre++post).map cost).sum ≤ budget - cost (replace s) := by
      simp only [List.map_append,List.sum_append]
      omega
    obtain ⟨d,⟨inPool,miss⟩,other⟩ := branches s hit affordable (pre++post) left
    refine ⟨d,inPool,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with before | tail
    · exact other t (List.mem_append_left _ before)
    · rcases List.mem_cons.mp tail with eq | after
      · exact fun h => miss (stronger s hit affordable d (by simpa only [eq] using h))
      · exact other t (List.mem_append_right _ after)

/-- If every attachment that blocks the chosen colouring already exceeds
the residual edge budget, the node closes immediately. -/
theorem terminal {C : Type u} {A : Type v} {cost : A → Nat} {blocks : A → C → Prop}
    {pool : C → Prop} {budget : Nat} (c : C) (member : pool c)
    (expensive : ∀ s, blocks s c → budget < cost s) : SafePool cost blocks pool budget := by
  apply pivot c member id
  · exact fun _ _ _ => Nat.le_refl _
  · exact fun _ _ _ _ h => h
  · intro s hit low
    exact False.elim ((Nat.not_lt_of_ge low) (expensive s hit))

end W868.CoverSearch

#print axioms W868.CoverSearch.pivot
#print axioms W868.CoverSearch.terminal
