import BooleanCertificate
namespace W247.DirectionDesign

def BlockFacts (D : Table) (b : Fin 143) : Prop :=
  (row D b).size = 6 ∧ (row D b).toList.Nodup ∧
    checks (fun p => (incidence D p).testBit b.val == (row D b).contains p) = true

theorem steiner_of_block_facts (D : Table) (hc : D.blocks.size = 143)
    (hb : ∀ b, BlockFacts D b) (hp : ∀ p, checks (singleB D p) = true) : Steiner D := by
  apply steiner_of_single_bits D
  · exact ⟨hc, fun b => ⟨(hb b).1, (hb b).2.1⟩⟩
  · intro p b
    exact eq_of_beq (checks_sound (hb b).2.2 p)
  · intro p q
    exact of_decide_eq_true (checks_sound (hp p) q)

theorem steiner_congr_blocks {D E : Table} (h : D.blocks = E.blocks) : Steiner D ↔ Steiner E := by
  cases D
  cases E
  cases h
  rfl
#print axioms steiner_of_block_facts
end W247.DirectionDesign
