import SixPinRulePhysical
import SixPinRuleCensus

namespace Erdos132.SixPinRules
open Erdos132.PackedSubword (Realizes)

theorem SingleBank.accepts_physical {b : SingleBank} (ok : b.valid=true) (complete : b.exhausts=true)
    (contradictions : ∀ g∈b.columns,∀ r∈g.rules,∀ [NeZero r.palette],¬Realizes r.order r.palette r.word)
    {raw : Nat} (small : raw<15625) (eligible : b.eligible raw=true) (actual : Model b.base raw) :
    raw∈b.accepted := by
  rcases SingleBank.classifies (b:=b) ok complete small eligible with h|h
  · exact h
  · obtain ⟨g,hg,r,hr,positive,rv,hm⟩:=h
    letI : NeZero r.palette:=⟨Nat.ne_of_gt positive⟩
    exact False.elim ((r.excludes rv hm (contradictions g hg r hr)) actual)

end Erdos132.SixPinRules
#print axioms Erdos132.SixPinRules.SingleBank.accepts_physical
