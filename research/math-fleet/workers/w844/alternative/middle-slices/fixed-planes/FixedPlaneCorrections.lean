module
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section

local notation "ℕ" => Nat

namespace H2Seg
def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))
end H2Seg
namespace H2Pop
def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (H2Seg.periodic g W) r)) r
def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)
end H2Pop
namespace W844FixedNative
theorem shift_cancel (z r : ℕ) : (z <<< r) >>> r = z := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  simp [show r ≤ r+j from Nat.le_add_right r j]

def planeSum (z mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => planeSum z mask i + ((z >>> i) &&& mask)

theorem planeSum_eq (z g depth : ℕ) : ∀ n,
    planeSum z (H2Seg.periodic g depth) n = H2Pop.classSum z g depth n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change planeSum z (H2Seg.periodic g depth) n + ((z >>> n) &&& H2Seg.periodic g depth) =
      H2Pop.classSum z g depth n + ((z &&& (H2Seg.periodic g depth <<< n)) >>> n)
    rw [ih, Nat.shiftRight_and_distrib, shift_cancel]


theorem chunk_transport (planePop ecnt : Nat → Nat → Nat)
    (planePop_eq : ∀ {z n : Nat}, z < 2^n → planePop z n = ecnt z n) (mask width : Nat) :
    Bool.rec (motive := fun _ => Nat) (planePop (mask % 2^width) width) 0 (Nat.beq width 0) =
      Bool.rec (motive := fun _ => Nat) (ecnt (Nat.mod mask (Nat.pow 2 width)) width) 0 (Nat.beq width 0) :=
  congrArg (fun v : Nat => Bool.rec (motive := fun _ => Nat) v 0 (Nat.beq width 0))
    (planePop_eq (Nat.mod_lt mask (Nat.two_pow_pos width)))
end W844FixedNative
#print axioms W844FixedNative.chunk_transport

#print axioms W844FixedNative.planeSum_eq
