prelude
import Init.Core
import Init.Tactics
import Init.NotationExtra
import Init.Classical
import Init.RCases

namespace W247.MarkedSplitArc

/-- A three-point set described by its entries. -/
inductive Slot where
  | first | second | third

/-- Any involution of a three-element index set fixes an index. -/
theorem fixed_slot (p : Slot → Slot) (order_two : ∀ i, p (p i) = i) :
    ∃ i, p i = i := by
  have ha := order_two .first
  have hb := order_two .second
  have hc := order_two .third
  cases a : p .first <;> cases b : p .second <;> cases c : p .third <;>
    first
    | exact ⟨.first, a⟩
    | exact ⟨.second, b⟩
    | exact ⟨.third, c⟩
    | simp_all

/-- A permutation preserving an injectively indexed triple induces an involution
on its indices whenever its square is the identity on points. -/
theorem invariant_triple_fixed {Point : Type} (g : Point → Point)
    (involution : ∀ x, g (g x) = x) (entries : Slot → Point)
    (injective : ∀ {i j}, entries i = entries j → i = j)
    (preserved : ∀ i, ∃ j, g (entries i) = entries j) :
    ∃ i, g (entries i) = entries i := by
  let p (i : Slot) := Classical.choose (preserved i)
  have hm (i : Slot) : g (entries i) = entries (p i) :=
    Classical.choose_spec (preserved i)
  have hp (i : Slot) : p (p i) = i := by
    apply injective
    calc
      entries (p (p i)) = g (entries (p i)) := (hm (p i)).symm
      _ = g (g (entries i)) := congrArg g (hm i).symm
      _ = entries i := involution _
  obtain ⟨i, hi⟩ := fixed_slot p hp
  exact ⟨i, (hm i).trans (congrArg entries hi)⟩

/-- The marked-line obstruction. The exterior triple is preserved. At any fixed
member its pencil supplies a preserved companion triple in the section and
disjoint from the fixed S-line. These geometric hypotheses imply a contradiction. -/
theorem no_fixed_companion {Point : Type} (g : Point → Point)
    (involution : ∀ x, g (g x) = x) (inSection onFixedLine : Point → Prop)
    (sectionFixed : ∀ x, inSection x → g x = x → onFixedLine x)
    (exterior : Slot → Point)
    (extInjective : ∀ {i j}, exterior i = exterior j → i = j)
    (extPreserved : ∀ i, ∃ j, g (exterior i) = exterior j)
    (companion : ∀ i, g (exterior i) = exterior i →
      ∃ line : Slot → Point,
        (∀ {u v}, line u = line v → u = v) ∧
        (∀ u, ∃ v, g (line u) = line v) ∧
        (∀ u, inSection (line u) ∧ ¬ onFixedLine (line u))) : False := by
  obtain ⟨i, hi⟩ := invariant_triple_fixed g involution exterior extInjective extPreserved
  obtain ⟨line, lineInjective, linePreserved, lineLocation⟩ := companion i hi
  obtain ⟨j, hj⟩ := invariant_triple_fixed g involution line lineInjective linePreserved
  exact (lineLocation j).2 (sectionFixed _ (lineLocation j).1 hj)

#print axioms fixed_slot
#print axioms invariant_triple_fixed
#print axioms no_fixed_companion

end W247.MarkedSplitArc
