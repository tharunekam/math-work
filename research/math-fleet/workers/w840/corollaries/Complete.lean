import OrderedTripleSymmetry
import CaseFalse
import CaseTrue

/-! Composition of the two original checked cases and its reversed and color-exchanged consequences. -/

namespace W840Complete

open OrderedTripleSymmetry

theorem registered : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H4_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1_H4_R1_H4_R1.main W840CaseFalse.closed W840CaseTrue.closed

def Pinned (g : Coloring 16) : Prop :=
  g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false ∧
    g 4 5 6 = true ∧ g 9 10 11 = true ∧ g 8 9 10 = false ∧ g 2 3 4 = false

theorem reversed_pins (g : Coloring 16) :
    Pinned (reverseColor g) ↔
      (g 7 8 9 = true ∧ g 6 8 9 = true ∧ g 6 7 9 = false ∧ g 6 7 8 = false ∧
       g 9 10 11 = true ∧ g 4 5 6 = true ∧ g 5 6 7 = false ∧ g 11 12 13 = false) :=
  Iff.rfl

theorem joined_without_five_point_witness (g : Coloring 16) (hp : Packet g)
    (no5 : ¬ Mono g true 5) (no6 : ¬ Mono g false 6) (pins : Pinned g) :
    Joined g 4 4 ∨ Joined g 5 3 := by
  rcases pins with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  cases extra : g 0 1 2
  · apply W840CaseFalse.W840Bridge.outcomeToJoined g hp no5 no6
    apply W840CaseFalse.W93Geom.finiteOutcome g hp
    intro u hu
    simp only [W840CaseFalse.W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · apply W840CaseTrue.W840Bridge.outcomeToJoined g hp no5 no6
    apply W840CaseTrue.W93Geom.finiteOutcome g hp
    intro u hu
    simp only [W840CaseTrue.W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem direct_or_reversed (g : Coloring 16) (hp : Packet g)
    (no5 : ¬ Mono g true 5) (no6 : ¬ Mono g false 6)
    (pins : Pinned g ∨ Pinned (reverseColor g)) :
    Joined g 4 4 ∨ Joined g 5 3 := by
  rcases pins with direct | rev
  · exact joined_without_five_point_witness g hp no5 no6 direct
  · have answer := joined_without_five_point_witness (reverseColor g) (packet_reverse hp)
      (fun h => no5 (mono_reverse_iff.mp h)) (fun h => no6 (mono_reverse_iff.mp h)) rev
    exact answer.imp joined_reverse_iff.mp joined_reverse_iff.mp

theorem color_exchanged (g : Coloring 16) (hp : Packet g)
    (no5 : ¬ Mono g false 5) (no6 : ¬ Mono g true 6)
    (pins : Pinned (exchange g) ∨ Pinned (reverseColor (exchange g))) :
    Joined g 4 4 ∨ Joined g 3 5 := by
  have answer := direct_or_reversed (exchange g) (packet_exchange hp)
    (fun h => no5 (mono_exchange_iff.mp h)) (fun h => no6 (mono_exchange_iff.mp h)) pins
  exact answer.imp joined_exchange_iff.mp joined_exchange_iff.mp

theorem classify (g : Coloring 16) (hp : Packet g) (pins : Pinned g ∨ Pinned (reverseColor g)) :
    Mono g true 5 ∨ Mono g false 6 ∨ Joined g 4 4 ∨ Joined g 5 3 := by
  by_cases h5 : Mono g true 5
  · exact Or.inl h5
  · by_cases h6 : Mono g false 6
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (direct_or_reversed g hp h5 h6 pins))

theorem classify_exchanged (g : Coloring 16) (hp : Packet g)
    (pins : Pinned (exchange g) ∨ Pinned (reverseColor (exchange g))) :
    Mono g false 5 ∨ Mono g true 6 ∨ Joined g 4 4 ∨ Joined g 3 5 := by
  by_cases h5 : Mono g false 5
  · exact Or.inl h5
  · by_cases h6 : Mono g true 6
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (color_exchanged g hp h5 h6 pins))

end W840Complete

#print axioms W840Complete.registered
#print axioms W840Complete.reversed_pins
#print axioms W840Complete.joined_without_five_point_witness
#print axioms W840Complete.direct_or_reversed
#print axioms W840Complete.color_exchanged
#print axioms W840Complete.classify
#print axioms W840Complete.classify_exchanged
