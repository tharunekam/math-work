module
prelude
public import Init
public import PrefixTransplant

@[expose] public section
namespace Erdos41.SixSiteLocality
open PrefixTransplant

theorem restrict {P Q : Nat → Prop} (whole : B3 Q) (inside : ∀x,P x → Q x) : B3 P := by
  intro u v hu hv lu lv equal
  exact whole _ _ (fun x hx => inside x (hu x hx)) (fun x hx => inside x (hv x hx)) lu lv equal

/-- An arbitrary, even infinite, batch of new sites has the B3 property
over an arbitrary old support whenever all of its at-most-six-site
subextensions do. The old support may overlap the batch. -/
theorem iff_six (A X : Nat → Prop) :
    B3 (fun x => A x ∨ X x) ↔
      ∀q : List Nat,q.length≤6 → Supported X q → B3 (fun x => A x ∨ x∈q) := by
  constructor
  · intro large q _ hq
    apply restrict large
    intro x hx
    exact hx.elim Or.inl (fun h => Or.inr (hq _ h))
  · intro localRule u v hu hv lu lv eq
    classical
    let q := (u++v).filter fun x => decide (X x)
    have bound : q.length≤6 := by
      have e := List.length_filter_le (fun x => decide (X x)) (u++v)
      simpa only [List.length_append,lu,lv] using e
    have support : Supported X q := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have cover (x : Nat) (inList : x∈u++v) (p : A x ∨ X x) : A x ∨ x∈q := by
      rcases p with old|fresh
      · exact Or.inl old
      · exact Or.inr (List.mem_filter.mpr ⟨inList,decide_eq_true fresh⟩)
    exact localRule q bound support u v
      (fun x hx => cover x (List.mem_append_left _ hx) (hu x hx))
      (fun x hx => cover x (List.mem_append_right _ hx) (hv x hx)) lu lv eq

end Erdos41.SixSiteLocality
#print axioms Erdos41.SixSiteLocality.iff_six
