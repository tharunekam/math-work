import Q3MaskLayout

open scoped Classical BigOperators

namespace MathFleet.W58.Q3Mask

open MathFleet.W58.Q3Certificate MathFleet.W58.Q3Sampling

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Pack the twelve local edge indicators into their lexicographic bit positions. -/
def encode (b : Fin 12 → Bool) : Fin 4096 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn b)).toNat, by
    simpa using (BitVec.ofBoolListLE (List.ofFn b)).isLt⟩

theorem decode (b : Fin 12 → Bool) (e : Fin 12) :
    edgeBit (encode b).val e.val = if b e then 1 else 0 := by
  let v := BitVec.ofBoolListLE (List.ofFn b)
  have hb : v.getLsbD e.val = b e := by
    simp [v, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, e.isLt]
  rw [edgeBit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
  change (v.getLsbD e.val).toNat = _
  rw [hb]
  cases b e <;> rfl

theorem endpoint_pair : ∀ (w : Fin 8) (i : Fin 3),
    let e := edgeId w i
    (w = low e ∧ stepWord w i = stepWord (low e) (axis e)) ∨
      (w = stepWord (low e) (axis e) ∧ stepWord w i = low e) := by decide +kernel

def squareTest (g : Fin 4096) : Prop :=
  ∀ (w : Fin 8) (i j : Fin 3), i ≠ j →
    ¬ (maskBit g.val w i = 1 ∧ maskBit g.val w j = 1 ∧
       maskBit g.val (stepWord w i) j = 1 ∧ maskBit g.val (stepWord w j) i = 1)

private instance (g : Fin 4096) : Decidable (squareTest g) := by
  unfold squareTest
  infer_instance

theorem faceMask : ∀ g : Fin 4096, noFullFace g.val = true ↔ squareTest g := by
  decide +kernel

end MathFleet.W58.Q3Mask

#print axioms MathFleet.W58.Q3Mask.decode
#print axioms MathFleet.W58.Q3Mask.endpoint_pair
#print axioms MathFleet.W58.Q3Mask.faceMask
