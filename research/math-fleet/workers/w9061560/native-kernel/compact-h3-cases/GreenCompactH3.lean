prelude
import GreenFourthTerminalProfile
import GreenH3Profile4Closed
import GreenH3Profile6Closed
import GreenH3Profile9Closed

/-! The proposition below is copied byte-for-byte from the parent's original H3 declaration.
The seven geometric proofs use the complete set of its original first-red seed masks. -/
set_option exponentiation.threshold 1024

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
def H3 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    ((c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = true) ∨
     (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = false ∧ c 78 = false ∧ c 80 = false ∧ c 82 = false)) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

namespace OMA.W315FirstRed.CompactSourceH3
def red0 : Nat := 0x5000000000010000000000000000

private theorem redFacts0 : ∀ x : Fin 218, Bit red0 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 64 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 108) (Nat.lor (Nat.shiftLeft (low 1) 110) (Nat.shiftLeft (low 1) 64))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

def blue0 : Nat := 0x2000000000000000000000000002082000000005500000000000000

private theorem blueFacts0 : ∀ x : Fin 218, Bit blue0 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 97) (Nat.lor (Nat.shiftLeft (low 1) 103) (Nat.lor (Nat.shiftLeft (low 1) 109) (Nat.lor (Nat.shiftLeft (low 1) 217) (Nat.lor (Nat.shiftLeft (low 1) 56) (Nat.lor (Nat.shiftLeft (low 1) 58) (Nat.lor (Nat.shiftLeft (low 1) 60) (Nat.shiftLeft (low 1) 62)))))))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

private theorem goal0 (closed0 : ClosedState 218 (red0, blue0)) (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = true)
    : Goal 218 c := by
  refine Classical.byContradiction (fun hn => ?_)
  apply closed0 c hn
  · intro x hx hb
    have he := redFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts0 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red1 : Nat := 0x5000000000100000000000000000

private theorem redFacts1 : ∀ x : Fin 218, Bit red1 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 68 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 108) (Nat.lor (Nat.shiftLeft (low 1) 110) (Nat.shiftLeft (low 1) 68))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

def blue1 : Nat := 0x2000000000000000000000000002082000000055500000000000000

private theorem blueFacts1 : ∀ x : Fin 218, Bit blue1 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 97) (Nat.lor (Nat.shiftLeft (low 1) 103) (Nat.lor (Nat.shiftLeft (low 1) 109) (Nat.lor (Nat.shiftLeft (low 1) 217) (Nat.lor (Nat.shiftLeft (low 1) 56) (Nat.lor (Nat.shiftLeft (low 1) 58) (Nat.lor (Nat.shiftLeft (low 1) 60) (Nat.lor (Nat.shiftLeft (low 1) 62) (Nat.lor (Nat.shiftLeft (low 1) 64) (Nat.shiftLeft (low 1) 66)))))))))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

private theorem goal1 (closed1 : ClosedState 218 (red1, blue1)) (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = true)
    : Goal 218 c := by
  refine Classical.byContradiction (fun hn => ?_)
  apply closed1 c hn
  · intro x hx hb
    have he := redFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts1 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red2 : Nat := 0x5000000004000000000000000000

private theorem redFacts2 : ∀ x : Fin 218, Bit red2 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 74 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 108) (Nat.lor (Nat.shiftLeft (low 1) 110) (Nat.shiftLeft (low 1) 74))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

def blue2 : Nat := 0x2000000000000000000000000002082000001555500000000000000

private theorem blueFacts2 : ∀ x : Fin 218, Bit blue2 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 97) (Nat.lor (Nat.shiftLeft (low 1) 103) (Nat.lor (Nat.shiftLeft (low 1) 109) (Nat.lor (Nat.shiftLeft (low 1) 217) (Nat.lor (Nat.shiftLeft (low 1) 56) (Nat.lor (Nat.shiftLeft (low 1) 58) (Nat.lor (Nat.shiftLeft (low 1) 60) (Nat.lor (Nat.shiftLeft (low 1) 62) (Nat.lor (Nat.shiftLeft (low 1) 64) (Nat.lor (Nat.shiftLeft (low 1) 66) (Nat.lor (Nat.shiftLeft (low 1) 68) (Nat.lor (Nat.shiftLeft (low 1) 70) (Nat.shiftLeft (low 1) 72))))))))))))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

private theorem goal2 (closed2 : ClosedState 218 (red2, blue2)) (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = true)
    : Goal 218 c := by
  refine Classical.byContradiction (fun hn => ?_)
  apply closed2 c hn
  · intro x hx hb
    have he := redFacts2 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts2 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red3 : Nat := 0x5000000040000000000000000000

private theorem redFacts3 : ∀ x : Fin 218, Bit red3 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 78 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 108) (Nat.lor (Nat.shiftLeft (low 1) 110) (Nat.shiftLeft (low 1) 78))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

def blue3 : Nat := 0x2000000000000000000000000002082000015555500000000000000

private theorem blueFacts3 : ∀ x : Fin 218, Bit blue3 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 97) (Nat.lor (Nat.shiftLeft (low 1) 103) (Nat.lor (Nat.shiftLeft (low 1) 109) (Nat.lor (Nat.shiftLeft (low 1) 217) (Nat.lor (Nat.shiftLeft (low 1) 56) (Nat.lor (Nat.shiftLeft (low 1) 58) (Nat.lor (Nat.shiftLeft (low 1) 60) (Nat.lor (Nat.shiftLeft (low 1) 62) (Nat.lor (Nat.shiftLeft (low 1) 64) (Nat.lor (Nat.shiftLeft (low 1) 66) (Nat.lor (Nat.shiftLeft (low 1) 68) (Nat.lor (Nat.shiftLeft (low 1) 70) (Nat.lor (Nat.shiftLeft (low 1) 72) (Nat.lor (Nat.shiftLeft (low 1) 74) (Nat.shiftLeft (low 1) 76))))))))))))))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

private theorem goal3 (closed3 : ClosedState 218 (red3, blue3)) (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = false)
    (e78 : c 78 = true)
    : Goal 218 c := by
  refine Classical.byContradiction (fun hn => ?_)
  apply closed3 c hn
  · intro x hx hb
    have he := redFacts3 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts3 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red4 : Nat := 0x5000000100000000000000000000

private theorem redFacts4 : ∀ x : Fin 218, Bit red4 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 80 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 108) (Nat.lor (Nat.shiftLeft (low 1) 110) (Nat.shiftLeft (low 1) 80))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

def blue4 : Nat := 0x2000000000000000000000000002082000055555500000000000000

private theorem blueFacts4 : ∀ x : Fin 218, Bit blue4 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 ∨ x.val = 78 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 97) (Nat.lor (Nat.shiftLeft (low 1) 103) (Nat.lor (Nat.shiftLeft (low 1) 109) (Nat.lor (Nat.shiftLeft (low 1) 217) (Nat.lor (Nat.shiftLeft (low 1) 56) (Nat.lor (Nat.shiftLeft (low 1) 58) (Nat.lor (Nat.shiftLeft (low 1) 60) (Nat.lor (Nat.shiftLeft (low 1) 62) (Nat.lor (Nat.shiftLeft (low 1) 64) (Nat.lor (Nat.shiftLeft (low 1) 66) (Nat.lor (Nat.shiftLeft (low 1) 68) (Nat.lor (Nat.shiftLeft (low 1) 70) (Nat.lor (Nat.shiftLeft (low 1) 72) (Nat.lor (Nat.shiftLeft (low 1) 74) (Nat.lor (Nat.shiftLeft (low 1) 76) (Nat.shiftLeft (low 1) 78)))))))))))))))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

private theorem goal4 (closed4 : ClosedState 218 (red4, blue4)) (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = false)
    (e78 : c 78 = false)
    (e80 : c 80 = true)
    : Goal 218 c := by
  refine Classical.byContradiction (fun hn => ?_)
  apply closed4 c hn
  · intro x hx hb
    have he := redFacts4 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts4 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red5 : Nat := 0x5000000400000000000000000000

private theorem redFacts5 : ∀ x : Fin 218, Bit red5 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 82 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 108) (Nat.lor (Nat.shiftLeft (low 1) 110) (Nat.shiftLeft (low 1) 82))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

def blue5 : Nat := 0x2000000000000000000000000002082000155555500000000000000

private theorem blueFacts5 : ∀ x : Fin 218, Bit blue5 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 ∨ x.val = 78 ∨ x.val = 80 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 97) (Nat.lor (Nat.shiftLeft (low 1) 103) (Nat.lor (Nat.shiftLeft (low 1) 109) (Nat.lor (Nat.shiftLeft (low 1) 217) (Nat.lor (Nat.shiftLeft (low 1) 56) (Nat.lor (Nat.shiftLeft (low 1) 58) (Nat.lor (Nat.shiftLeft (low 1) 60) (Nat.lor (Nat.shiftLeft (low 1) 62) (Nat.lor (Nat.shiftLeft (low 1) 64) (Nat.lor (Nat.shiftLeft (low 1) 66) (Nat.lor (Nat.shiftLeft (low 1) 68) (Nat.lor (Nat.shiftLeft (low 1) 70) (Nat.lor (Nat.shiftLeft (low 1) 72) (Nat.lor (Nat.shiftLeft (low 1) 74) (Nat.lor (Nat.shiftLeft (low 1) 76) (Nat.lor (Nat.shiftLeft (low 1) 78) (Nat.shiftLeft (low 1) 80))))))))))))))))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

private theorem goal5 (closed5 : ClosedState 218 (red5, blue5)) (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = false)
    (e78 : c 78 = false)
    (e80 : c 80 = false)
    (e82 : c 82 = true)
    : Goal 218 c := by
  refine Classical.byContradiction (fun hn => ?_)
  apply closed5 c hn
  · intro x hx hb
    have he := redFacts5 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts5 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def red6 : Nat := 0x5000000000000000000000000000

private theorem redFacts6 : ∀ x : Fin 218, Bit red6 x.val → x.val = 108 ∨ x.val = 110 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 108) (Nat.shiftLeft (low 1) 110)) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

def blue6 : Nat := 0x2000000000000000000000000002082000555555500000000000000

private theorem blueFacts6 : ∀ x : Fin 218, Bit blue6 x.val → x.val = 97 ∨ x.val = 103 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val = 56 ∨ x.val = 58 ∨ x.val = 60 ∨ x.val = 62 ∨ x.val = 64 ∨ x.val = 66 ∨ x.val = 68 ∨ x.val = 70 ∨ x.val = 72 ∨ x.val = 74 ∨ x.val = 76 ∨ x.val = 78 ∨ x.val = 80 ∨ x.val = 82 := by
  intro x
  change Bit (Nat.lor (Nat.shiftLeft (low 1) 97) (Nat.lor (Nat.shiftLeft (low 1) 103) (Nat.lor (Nat.shiftLeft (low 1) 109) (Nat.lor (Nat.shiftLeft (low 1) 217) (Nat.lor (Nat.shiftLeft (low 1) 56) (Nat.lor (Nat.shiftLeft (low 1) 58) (Nat.lor (Nat.shiftLeft (low 1) 60) (Nat.lor (Nat.shiftLeft (low 1) 62) (Nat.lor (Nat.shiftLeft (low 1) 64) (Nat.lor (Nat.shiftLeft (low 1) 66) (Nat.lor (Nat.shiftLeft (low 1) 68) (Nat.lor (Nat.shiftLeft (low 1) 70) (Nat.lor (Nat.shiftLeft (low 1) 72) (Nat.lor (Nat.shiftLeft (low 1) 74) (Nat.lor (Nat.shiftLeft (low 1) 76) (Nat.lor (Nat.shiftLeft (low 1) 78) (Nat.lor (Nat.shiftLeft (low 1) 80) (Nat.shiftLeft (low 1) 82)))))))))))))))))) x.val → _
  simp only [bit_or, OMA.GreenP110Replay.bit_singleton, imp_self]

private theorem goal6 (closed6 : ClosedState 218 (red6, blue6)) (c : Nat → Bool)
    (e108 : c 108 = true)
    (e110 : c 110 = true)
    (e97 : c 97 = false)
    (e103 : c 103 = false)
    (e109 : c 109 = false)
    (e217 : c 217 = false)
    (e56 : c 56 = false)
    (e58 : c 58 = false)
    (e60 : c 60 = false)
    (e62 : c 62 = false)
    (e64 : c 64 = false)
    (e66 : c 66 = false)
    (e68 : c 68 = false)
    (e70 : c 70 = false)
    (e72 : c 72 = false)
    (e74 : c 74 = false)
    (e76 : c 76 = false)
    (e78 : c 78 = false)
    (e80 : c 80 = false)
    (e82 : c 82 = false)
    : Goal 218 c := by
  refine Classical.byContradiction (fun hn => ?_)
  apply closed6 c hn
  · intro x hx hb
    have he := redFacts6 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl <;> assumption
  · intro x hx hb
    have he := blueFacts6 ⟨x, hx⟩ (by simpa [AtBit] using hb)
    dsimp only at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


theorem from_closed (h0 : ClosedState 218 (red0, blue0)) (h1 : ClosedState 218 (red1, blue1)) (h2 : ClosedState 218 (red2, blue2)) (h3 : ClosedState 218 (red3, blue3)) (h4 : ClosedState 218 (red4, blue4)) (h5 : ClosedState 218 (red5, blue5)) (h6 : ClosedState 218 (red6, blue6)) : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro c e108 e110 e97 e103 e109 e217 hcase
  rcases hcase with case0 | case1 | case2 | case3 | case4 | case5 | case6
  · rcases case0 with ⟨x56, x58, x60, x62, x64⟩
    exact goal0 h0 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64
  · rcases case1 with ⟨x56, x58, x60, x62, x64, x66, x68⟩
    exact goal1 h1 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68
  · rcases case2 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74⟩
    exact goal2 h2 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74
  · rcases case3 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78⟩
    exact goal3 h3 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76 x78
  · rcases case4 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80⟩
    exact goal4 h4 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76 x78 x80
  · rcases case5 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80, x82⟩
    exact goal5 h5 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76 x78 x80 x82
  · rcases case6 with ⟨x56, x58, x60, x62, x64, x66, x68, x70, x72, x74, x76, x78, x80, x82⟩
    exact goal6 h6 c e108 e110 e97 e103 e109 e217 x56 x58 x60 x62 x64 x66 x68 x70 x72 x74 x76 x78 x80 x82

end OMA.W315FirstRed.CompactSourceH3

namespace OMA.GreenP110Replay

theorem compact_H3 : OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 :=
  OMA.W315FirstRed.CompactSourceH3.from_closed
    OMA.W315FirstRed.Window.Fast.HuffmanProfile4.closed
    OMA.W315FirstRed.Window.Fast.HuffmanProfile6.closed
    OMA.W315FirstRed.Window.Fast.HuffmanProfile9.closed
    OMA.W315FirstRed.Window.Fast.HuffmanProfile11.closed
    OMA.W315FirstRed.Window.Fast.HuffmanProfile12.closed
    OMA.W315FirstRed.Window.Fast.HuffmanProfile13.closed
    OMA.W315FirstRed.Window.Fast.HuffmanProfile14.closed

#print axioms OMA.GreenP110Replay.compact_H3

end OMA.GreenP110Replay
