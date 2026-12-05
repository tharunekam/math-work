import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace FleetHelpers.ThirteenForkCritical

/-- An oriented fork on three specified positions. -/
def Fork {V : Type*} (r : V → V → Prop) (a b c : V) : Prop :=
  (r a b ∧ r a c) ∨ (r b a ∧ r b c) ∨ (r c a ∧ r c b)

def FourFork {V : Type*} (r : V → V → Prop) (a b c h : V) : Prop :=
  Fork r a b c ∨ Fork r a b h ∨ Fork r a c h ∨ Fork r b c h

/-- In the residual degree case, h receives from b and c, and its
exceptional low vertex a sends its sole internal arc to b. -/
theorem forkless_exception {V : Type*} (r : V → V → Prop)
    (asym : ∀ {x y}, r x y → ¬r y x) {a b c h : V}
    (ab : r a b) (ac : ¬r a c) (ca : ¬r c a) (bc : ¬r b c) (cb : ¬r c b)
    (ah : ¬r a h) (bh : r b h) (ch : r c h) : ¬FourFork r a b c h := by
  have ba := asym ab
  have hb := asym bh
  have hc := asym ch
  unfold FourFork Fork
  tauto

/-- Four proposed high out-neighbours and two separate mandatory low
out-neighbours cannot all fit in an outgoing neighbourhood of size four. -/
theorem missing_recipient {V : Type*} [DecidableEq V] (out highs : Finset V)
    {zero b : V} (cardOut : out.card ≤ 4) (cardHighs : highs.card = 4)
    (zeroMem : zero ∈ out) (bMem : b ∈ out) (different : zero ≠ b)
    (zeroLow : zero ∉ highs) (bLow : b ∉ highs) :
    ∃ h ∈ highs, h ∉ out := by
  classical
  by_contra! all
  have sub : insert zero (insert b highs) ⊆ out := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · simpa [h] using zeroMem
    · rcases Finset.mem_insert.mp h with h | h
      · simpa [h] using bMem
      · exact all i h
  have notMem : zero ∉ insert b highs := by simp [different,zeroLow]
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem notMem, Finset.card_insert_of_notMem bLow, cardHighs] at bound
  omega

/-- The low and high classes derived in the 172-edge residual case
force a forkless four-set, regardless of the directions among the highs. -/
theorem residual_impossible {V : Type*} [DecidableEq V] (r : V → V → Prop)
    (asym : ∀ {x y}, r x y → ¬r y x) (out highs : Finset V) {zero a b c : V}
    (sound : ∀ i, i ∈ out ↔ r a i)
    (cardOut : out.card ≤ 4) (cardHighs : highs.card = 4)
    (az : r a zero) (ab : r a b) (different : zero ≠ b)
    (zeroLow : zero ∉ highs) (bLow : b ∉ highs)
    (ac : ¬r a c) (ca : ¬r c a) (bc : ¬r b c) (cb : ¬r c b)
    (incoming : ∀ h ∈ highs, ¬r a h → r b h ∧ r c h)
    (coverage : ∀ h ∈ highs, FourFork r a b c h) : False := by
  obtain ⟨h,hh,absent⟩ := missing_recipient out highs cardOut cardHighs
    ((sound zero).mpr az) ((sound b).mpr ab) different zeroLow bLow
  have ah : ¬r a h := fun ha => absent ((sound h).mpr ha)
  obtain ⟨bh,ch⟩ := incoming h hh ah
  exact forkless_exception r asym ab ac ca bc cb ah bh ch (coverage h hh)

#print axioms forkless_exception
#print axioms missing_recipient
#print axioms residual_impossible
end FleetHelpers.ThirteenForkCritical
