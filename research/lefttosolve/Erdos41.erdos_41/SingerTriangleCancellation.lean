module
prelude
public import Init.Data.List.Perm
public import Init.RCases

@[expose] public section
namespace Erdos41.SingerTriangleCancellation

/-- The two labelled assignments of a two-element multiset. -/
theorem pair_assignments {α : Type u} {a b c d : α} (h : [a,b].Perm [c,d]) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha := h.mem_iff.mp (show a ∈ [a,b] from .head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ac | ad
  · subst c
    exact Or.inl ⟨rfl, List.singleton_perm_singleton.mp h.cons_inv⟩
  · subst d
    have k : [a,b].Perm [a,c] := h.trans (List.Perm.swap a c [])
    exact Or.inr ⟨rfl, List.singleton_perm_singleton.mp k.cons_inv⟩

/-- A triangle built from three nonzero differences in a B₃ chart has just
the two orientations of a translated copy of the original vertices. -/
theorem triangle_orientations {α : Type u} {a b c d e f : α}
    (h : [a,c,f].Perm [b,d,e]) (ab : a ≠ b) (cd : c ≠ d) (fe : f ≠ e) :
    (a = d ∧ c = e ∧ f = b) ∨ (a = e ∧ c = b ∧ f = d) := by
  have ha := h.mem_iff.mp (show a ∈ [a,c,f] from .head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with bad | ad | ae
  · exact (ab bad).elim
  · subst d
    have k : [a,c,f].Perm [a,b,e] := h.trans (List.Perm.swap a b [e])
    rcases pair_assignments k.cons_inv with h₁ | h₂
    · exact (fe h₁.2).elim
    · exact Or.inl ⟨rfl,h₂.1,h₂.2⟩
  · subst e
    have k : [a,c,f].Perm [a,b,d] := h.trans (List.perm_append_singleton a [b,d])
    rcases pair_assignments k.cons_inv with h₁ | h₂
    · exact Or.inr ⟨rfl,h₁.1,h₁.2⟩
    · exact (cd h₂.1).elim

/-- Outside the original chart a proper signed value determines its negative
site and its unordered pair of positive sites. -/
theorem proper_completions {α : Type u} {a b c d e f : α}
    (h : [a,b,f].Perm [d,e,c]) (ac : a ≠ c) (bc : b ≠ c) :
    f = c ∧ ((a = d ∧ b = e) ∨ (a = e ∧ b = d)) := by
  have hc := h.mem_iff.mpr (show c ∈ [d,e,c] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ca | cb | cf
  · exact (ac ca.symm).elim
  · exact (bc cb.symm).elim
  · subst f
    have left : [c,a,b].Perm [a,b,c] := (List.perm_append_singleton c [a,b]).symm
    have right : [d,e,c].Perm [c,d,e] := List.perm_append_singleton c [d,e]
    exact ⟨rfl,pair_assignments ((left.trans h).trans right).cons_inv⟩

end Erdos41.SingerTriangleCancellation

#print axioms Erdos41.SingerTriangleCancellation.pair_assignments
#print axioms Erdos41.SingerTriangleCancellation.triangle_orientations
#print axioms Erdos41.SingerTriangleCancellation.proper_completions
