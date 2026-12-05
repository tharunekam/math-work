import Lean

namespace W93

abbrev Sign := Fin 16 → Fin 16 → Fin 16 → Bool

def Packet (g : Sign) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem fill_packet {g : Sign} (hp : Packet g) {a b c d : Fin 16} {t : Bool}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hfirst : g a b c = t) (hlast : g b c d = t) :
    g a b d = t ∧ g a c d = t := by
  rcases hp a b c d hab hbc hcd with h | h | h
  · exact ⟨h.1.symm.trans hfirst, h.2.symm.trans (h.1.symm.trans hfirst)⟩
  · exact ⟨h.1.symm.trans hfirst, h.2.trans hlast⟩
  · exact ⟨h.1.trans (h.2.trans hlast), h.2.trans hlast⟩

theorem fixed_four_cup {g : Sign} (hp : Packet g)
    (h679 : g 6 7 9 = true) (h7910 : g 7 9 10 = true) :
    g 6 7 10 = true ∧ g 6 9 10 = true :=
  fill_packet hp (by decide) (by decide) (by decide) h679 h7910

#print axioms fill_packet
#print axioms fixed_four_cup
end W93
