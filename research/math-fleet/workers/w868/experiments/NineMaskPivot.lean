module
prelude
public import W868Draft.NineMaskSemantics

@[expose] public section
namespace W868.NineMasks

open W868.CoverSearch

theorem pivot {E budget m : Nat} {triangles : List Triple} {previous : List Mask}
    (c : Nat) (valid : Pool E previous c)
    (children : ∀ s : Attachment triangles, blocks s.val c = true → 4 ≤ cost s.val →
      cost s.val + 4*m ≤ budget →
      Task E triangles (s.val :: previous) (budget-cost s.val) m) :
    Task E triangles previous budget (m+1) := by
  apply counted_pivot c valid
  intro s hit floor bound xs size large fits
  obtain ⟨d,⟨proper,avoids⟩,clear⟩ := children s hit floor bound xs size large fits
  refine ⟨d,⟨⟨proper,fun a ha => avoids a (List.mem_cons_of_mem _ ha)⟩,?_⟩,clear⟩
  intro bad
  have missing := avoids s.val List.mem_cons_self
  exact Bool.false_ne_true (missing.symm.trans bad)

end W868.NineMasks

#print axioms W868.NineMasks.pivot
