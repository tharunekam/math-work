import EnumPalette
import OrbitInduction

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Finite verification of the closed-form index in all six orderings. -/
theorem index_three : ∀ a b c : Point, a ≠ b → a ≠ c → b ≠ c →
    idOf a.val b.val c.val < 165 ∧ decodeBlock (idOf a.val b.val c.val) = {a,b,c} := by
  decide +kernel

theorem encode_block {E : Block} (h : E.card = 3) :
    ∃ i, i < 165 ∧ decodeBlock i = E := by
  obtain ⟨a,b,c,hab,hac,hbc,eqn⟩ := Finset.card_eq_three.mp h
  exact ⟨_,(index_three a b c hab hac hbc).1,
    (index_three a b c hab hac hbc).2.trans eqn.symm⟩

theorem decoded_components (i : Nat) (hi : i < 165) :
    let (a,b,c) := fastDecode i
    a < b ∧ b < c ∧ c < 11 := by
  have h := List.all_eq_true.mp all_codes_roundtrip i (List.mem_range.mpr hi)
  rcases eqn : fastDecode i with ⟨a,b,c⟩
  simp only [eqn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

#print axioms encode_block
end EFL11.CodeBridge
