import Lean

/-!
The packet predicate and the central signs below are the literal finite-16
expressions from the registered two-positive-sign case of Erdős 107.
The related chain argument follows @bajisci's upstream PR #177692.
-/

namespace W116HypothesisAudit

abbrev Table := Fin 16 → Fin 16 → Fin 16 → Bool

def Packet (g : Table) : Prop := ∀ a b c d, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

def CentralFour (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false

def CentralMiddle (g : Table) : Prop :=
  g 6 7 9 = true ∧ g 6 8 9 = false

theorem packet_of_unequal_middles {g : Table} (hp : Packet g) {a b c d : Fin 16}
    (ab : a < b) (bc : b < c) (cd : c < d) (different : g a b d ≠ g a c d) :
    g a b c = g a b d ∧ g b c d = g a c d := by
  rcases hp a b c d ab bc cd with first | second | third
  · exact (different first.2).elim
  · exact ⟨second.1, second.2.symm⟩
  · exact (different third.1).elim

theorem central_iff_middle (g : Table) (hp : Packet g) :
    CentralFour g ↔ CentralMiddle g := by
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2.1⟩
  · rintro ⟨left, right⟩
    have different : g 6 7 9 ≠ g 6 8 9 := by simp [left, right]
    have ends := packet_of_unequal_middles hp (a := 6) (b := 7) (c := 8) (d := 9)
      (by decide) (by decide) (by decide) different
    exact ⟨ends.1.trans left, left, right, ends.2.trans right⟩

theorem replace_central_assumption (rest conclusion : Table → Prop) :
    (∀ g, Packet g → rest g → CentralFour g → conclusion g) ↔
    (∀ g, Packet g → rest g → CentralMiddle g → conclusion g) := by
  constructor
  · intro forward g hp hr middle
    exact forward g hp hr ((central_iff_middle g hp).2 middle)
  · intro backward g hp hr central
    exact backward g hp hr ((central_iff_middle g hp).1 central)

theorem outer_signs_allow_true_middles :
    ∃ g : Table, Packet g ∧ g 6 7 8 = true ∧ g 7 8 9 = false ∧
      g 6 7 9 = true ∧ g 6 8 9 = true := by
  let g : Table := fun a _ _ => decide (a = 6)
  have hp : Packet g := by
    intro a b c d _ _ _
    exact Or.inl ⟨rfl, rfl⟩
  exact ⟨g, hp, by decide, by decide, by decide, by decide⟩

theorem outer_signs_allow_false_middles :
    ∃ g : Table, Packet g ∧ g 6 7 8 = true ∧ g 7 8 9 = false ∧
      g 6 7 9 = false ∧ g 6 8 9 = false := by
  let g : Table := fun _ _ c => decide (c = 8)
  have hp : Packet g := by
    intro a b c d _ _ _
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  exact ⟨g, hp, by decide, by decide, by decide, by decide⟩

end W116HypothesisAudit

#print axioms W116HypothesisAudit.packet_of_unequal_middles
#print axioms W116HypothesisAudit.central_iff_middle
#print axioms W116HypothesisAudit.replace_central_assumption
#print axioms W116HypothesisAudit.outer_signs_allow_true_middles
#print axioms W116HypothesisAudit.outer_signs_allow_false_middles
