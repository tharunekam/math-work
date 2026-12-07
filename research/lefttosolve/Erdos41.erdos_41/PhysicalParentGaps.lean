module
prelude
public import PrimitiveGapExclusion
public import Init.Omega

@[expose] public section
namespace Erdos41.PhysicalParentGaps
open Erdos41.ListTripleBridge Erdos41.PrimitiveGapExclusion

/-- An ordinary four-site positive displacement from a finite parent
continues to exclude native gaps in every B₃ extension. -/
theorem allowed {P Q : Nat → Prop} (unique : Unique Q)
    (included : ∀ x, P x → Q x) (allowedGap : Nat → Prop)
    {H : Nat} (cover : ∀ d, 0 < d → d ≤ H → allowedGap d ∨ Witness P d)
    {a b : Nat} (ha : Q a) (hb : Q b) (ab : a < b) (window : b ≤ a+H) :
    allowedGap (b-a) := by
  rcases cover (b-a) (by omega) (by omega) with yes | witnessed
  · exact yes
  · obtain ⟨u,v,w,x,hu,hv,hw,hx,distinct,eq⟩ := witnessed
    have full : Witness Q (b-a) :=
      ⟨u,v,w,x,included _ hu,included _ hv,included _ hw,included _ hx,distinct,eq⟩
    exact False.elim (excludes unique full ha hb (by omega))

/-- If only one positive short displacement escapes the proper four-site
certificate, no three ambient sites can occupy the given width. -/
theorem at_most_two {P Q : Nat → Prop} (unique : Unique Q)
    (included : ∀ x, P x → Q x) {H hole : Nat}
    (cover : ∀ d, 0 < d → d ≤ H → d=hole ∨ Witness P d)
    {a b c : Nat} (ha : Q a) (hb : Q b) (hc : Q c)
    (ab : a < b) (bc : b < c) (window : c ≤ a+H) : False := by
  have h₁ : b-a=hole := allowed unique included (fun d => d=hole) cover ha hb ab (by omega)
  have h₂ : c-b=hole := allowed unique included (fun d => d=hole) cover hb hc bc (by omega)
  have h₃ : c-a=hole := allowed unique included (fun d => d=hole) cover ha hc (by omega) window
  omega

end Erdos41.PhysicalParentGaps
#print axioms Erdos41.PhysicalParentGaps.allowed
#print axioms Erdos41.PhysicalParentGaps.at_most_two
