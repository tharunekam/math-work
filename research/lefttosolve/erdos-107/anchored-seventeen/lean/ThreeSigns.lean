import Complete
import E107Geometry

/-! Three prescribed triples force a homogeneous set or two joined chains in any
larger finite ordered coloring that contains this sixteen-point configuration. -/

namespace E107Joint

open E107Geometry

theorem joined_of_three_signs (g : Coloring 16) (hp : Packet g)
    (no5 : ¬ Mono g true 5) (no6 : ¬ Mono g false 6)
    (h0 : g 6 7 8 = true) (h2 : g 6 7 9 = false) (h4 : g 4 5 6 = true) :
    Joined g 4 4 ∨ Joined g 5 3 := by
  have base := complete_base g hp h0 h2 h4
  have h1 := base.2.1
  have h3 := base.2.2.2.1
  cases x : g 8 10 11 <;> cases y : g 11 12 13
  · cases cut : g 0 1 2
    · apply Case389_H1.W389Bridge.outcomeToJoined g hp no5 no6
      apply Case389_H1.W93Geom.finiteOutcome g hp
      intro u hu
      simp only [Case389_H1.W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · apply Case389_H2.W389Bridge.outcomeToJoined g hp no5 no6
      apply Case389_H2.W93Geom.finiteOutcome g hp
      intro u hu
      simp only [Case389_H2.W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · apply Case250_H3.W250Bridge.outcomeToJoined g hp no5 no6
    apply Case250_H3.W93Geom.finiteOutcome g hp
    exact Case250_H3.W250Bridge.baseUnits_hold h0 h1 h2 h3 h4 x y
  · cases c : g 10 11 12 <;> cases d : g 13 14 15
    · exact OMA.noWitnessW245H1 g hp no5 no6 base ⟨x, y⟩ c d
    · exact OMA.noWitnessW245H2 g hp no5 no6 base ⟨x, y⟩ c d
    · exact OMA.noWitnessW245H3 g hp no5 no6 base ⟨x, y⟩ c d
    · exact OMA.noWitnessW245H4 g hp no5 no6 base ⟨x, y⟩ c d
  · by_contra noJoined
    have exclude : ¬ (Mono g true 5 ∨ Mono g false 6 ∨ Joined g 4 4 ∨ Joined g 5 3) :=
      fun outcome => outcome.elim no5 (fun rest => rest.elim no6 noJoined)
    have first := Case140_H1.closed g hp base ⟨x,y⟩ exclude
    have second := Case140_H2.closed g hp base ⟨x,y⟩ first exclude
    exact exclude (Case140_H3.closed g hp base ⟨x,y⟩ first second)

theorem three_sign_classification (g : Coloring 16) (hp : Packet g)
    (h0 : g 6 7 8 = true) (h2 : g 6 7 9 = false) (h4 : g 4 5 6 = true) :
    Mono g true 5 ∨ Mono g false 6 ∨ Joined g 4 4 ∨ Joined g 5 3 := by
  by_cases no5 : Mono g true 5
  · exact Or.inl no5
  by_cases no6 : Mono g false 6
  · exact Or.inr (Or.inl no6)
  exact Or.inr (Or.inr (joined_of_three_signs g hp no5 no6 h0 h2 h4))

theorem embedded_three_sign_classification {n : Nat} (e : Fin 16 ↪o Fin n)
    (g : Coloring n) (hp : Packet g)
    (first : g (e 6) (e 7) (e 8) = true) (second : g (e 6) (e 7) (e 9) = false)
    (third : g (e 4) (e 5) (e 6) = true) :
    Mono g true 5 ∨ Mono g false 6 ∨ Joined g 4 4 ∨ Joined g 5 3 := by
  rcases three_sign_classification (restrict e g) (packet_restrict e hp) first second third with
    h | h | h | h
  · exact Or.inl (mono_of_restrict e h)
  · exact Or.inr (Or.inl (mono_of_restrict e h))
  · exact Or.inr (Or.inr (Or.inl (joined_of_restrict e h)))
  · exact Or.inr (Or.inr (Or.inr (joined_of_restrict e h)))

end E107Joint

#print axioms E107Joint.joined_of_three_signs
#print axioms E107Joint.three_sign_classification
#print axioms E107Joint.embedded_three_sign_classification
