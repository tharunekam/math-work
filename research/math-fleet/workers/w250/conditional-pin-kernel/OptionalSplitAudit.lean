import Init

namespace W40Coloring

abbrev Point := Fin 16
abbrev Coloring := Point → Point → Point → Bool

def Packet (h : Coloring) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

def Outcome (h : Coloring) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

end W40Coloring

namespace W40Rules
open W40Coloring
abbrev Unit := (W40Coloring.Point × W40Coloring.Point × W40Coloring.Point) × Bool
def UnitHolds (h : Coloring) (u : Unit) : Prop :=
  h u.1.1 u.1.2.1 u.1.2.2 = u.2

def UnitsHold (h : Coloring) (units : List Unit) : Prop :=
  ∀ u ∈ units, UnitHolds h u

end W40Rules


namespace W250Bridge
open W40Coloring
theorem appendUnits_hold {g : Coloring} {L R : List W40Rules.Unit}
    (hl : W40Rules.UnitsHold g L) (hr : W40Rules.UnitsHold g R) :
    W40Rules.UnitsHold g (L ++ R) := by
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · exact hl u h
  · exact hr u h


end W250Bridge

namespace W250Bridge

theorem joinOnOrientation (pins : List W40Rules.Unit) (a b c : W40Coloring.Point)
    (whenFalse : ∀ g : W40Coloring.Coloring, W40Coloring.Packet g →
      W40Rules.UnitsHold g (pins ++ [((a,b,c),false)]) → W40Coloring.Outcome g)
    (whenTrue : ∀ g : W40Coloring.Coloring, W40Coloring.Packet g →
      W40Rules.UnitsHold g (pins ++ [((a,b,c),true)]) → W40Coloring.Outcome g) :
    ∀ g : W40Coloring.Coloring, W40Coloring.Packet g →
      W40Rules.UnitsHold g pins → W40Coloring.Outcome g := by
  intro g hp known
  have single : W40Rules.UnitsHold g [((a,b,c),g a b c)] := by
    intro u hu
    have eq : u = ((a,b,c),g a b c) := List.mem_singleton.mp hu
    subst u
    rfl
  have extend := appendUnits_hold known single
  cases e : g a b c with
  | false => exact whenFalse g hp (e ▸ extend)
  | true => exact whenTrue g hp (e ▸ extend)

end W250Bridge

#print axioms W250Bridge.joinOnOrientation
