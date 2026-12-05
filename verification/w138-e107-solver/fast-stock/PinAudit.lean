namespace Erdos107W138

abbrev Coloring := Fin 16 → Fin 16 → Fin 16 → Bool

/-- The four signs of one increasing quadruple have at most one change. -/
def Packet (g : Coloring) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

theorem middle_of_packet {a b c d v : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d))
    (hb : b = v) (hd : d = v) : c = v :=
  h.elim (fun h₁ => h₁.2.symm.trans hb)
    (fun tail => tail.elim (fun h₂ => h₂.2.trans hd) (fun h₃ => h₃.1.symm.trans hb))

/-- The H1 pins force an eighth sign on the quadruple (5,7,8,9). -/
theorem forced_589 (g : Coloring) (p : Packet g)
    (h579 : g 5 7 9 = false) (h789 : g 7 8 9 = false) : g 5 8 9 = false :=
  middle_of_packet (p 5 7 8 9 (by decide) (by decide) (by decide)) h579 h789

#print axioms middle_of_packet
#print axioms forced_589

end Erdos107W138
