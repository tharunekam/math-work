import FastGeometry

namespace W40MaskGeometry
open W40Coloring W40Bridge W40Rules W40PackedBoard

def literalBit (l : Lit) : Nat := 1 <<< (2 * l.1 + l.2.toNat)

def encode : List Lit → Nat
  | [] => 0
  | l :: ls => literalBit l ||| encode ls

def models (v : Nat → Bool) (bits : Nat) : Prop :=
  ∃ x, bits.testBit (2*x+(v x).toNat) = true

theorem contains {l : Lit} {c : List Lit} (hl : l ∈ c) :
    (encode c).testBit (2*l.1+l.2.toNat) = true := by
  induction c with
  | nil => simp at hl
  | cons a tail ih =>
    rcases List.mem_cons.mp hl with rfl | hm
    · simp [encode, literalBit, Nat.testBit_or, Nat.one_shiftLeft]
    · simp [encode, Nat.testBit_or, ih hm]

theorem encode_models {v : Nat → Bool} {c : List Lit} (hc : modelsClause v c) :
    models v (encode c) := by
  obtain ⟨⟨x,s⟩,hm,he⟩ := hc
  refine ⟨x, ?_⟩
  change v x = s at he
  rw [he]
  exact contains hm

def row (first second : Bool) (i : Nat) : Nat :=
  encode (W40FastGeometry.clause first second i)

theorem row_models {h : Coloring} {first second : Bool}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h (W40Cases.unitsFor first second))
    (i : Nat) : models (denseValue h) (row first second i) := by
  unfold row
  apply encode_models
  rw [← W40FastGeometry.clause_eq]
  exact W40Grouped.clause_sound hp hn hu i

end W40MaskGeometry
#print axioms W40MaskGeometry.row_models
