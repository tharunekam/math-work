import W51NormalizedEdge

namespace W51.PackedRightful
open W51.RightfulReturn (R R_zero R_step)

def encode : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | w+1, f => 2^1*encode w (fun i => f (i+1)) + (if f 0 then 1 else 0)

theorem encode_lt (w : Nat) (f : Nat → Bool) : encode w f<2^w := by
  induction w generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ w ih =>
    have bound := ih (fun i => f (i+1))
    rw [encode,Nat.pow_succ]
    cases f 0 <;> simp_all <;> omega

theorem encode_read (w : Nat) (f : Nat → Bool) (j : Nat) (inside : j<w) :
    (encode w f).testBit j=f j := by
  induction w generalizing f j with
  | zero => omega
  | succ w ih =>
    let b : Nat := if f 0 then 1 else 0
    have low : b<2^1 := by dsimp [b]; cases f 0 <;> decide
    change (2^1*encode w (fun i => f (i+1))+b).testBit j=f j
    rw [Nat.testBit_two_pow_mul_add _ low]
    cases j with
    | zero =>
      change b.testBit 0=f 0
      dsimp only [b]
      cases f 0 <;> rfl
    | succ j =>
      rw [if_neg (by omega : ¬j+1<1),show j+1-1=j by omega]
      exact ih _ _ (by omega)

def advance (w x : Nat) := (x ^^^ ((x <<< 1) ||| (x <<< 2))) % 2^w

def run (w : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => advance w (run w n x)

private theorem first (w x : Nat) (inside : 0<w) : (advance w x).testBit 0=x.testBit 0 := by
  simp only [advance,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases x.testBit 0 <;> rfl

private theorem second (w x : Nat) (inside : 1<w) (black : x.testBit 0=true) :
    (advance w x).testBit 1 = !(x.testBit 1) := by
  simp only [advance,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
  change (x.testBit 1 ^^ ((true && x.testBit 0) || (false && x.testBit 0)))=_
  rw [black]
  cases x.testBit 1 <;> rfl

private theorem interior (w x j : Nat) (inside : j+2<w) :
    (advance w x).testBit (j+2)=xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) := by
  simp only [advance,Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega : 1≤j+2),
    decide_eq_true (by omega : 2≤j+2),show j+2-1=j+1 by omega,show j+2-2=j by omega]

theorem trace (q : Nat → Bool) (start w x : Nat)
    (initial : ∀ j, j<w → x.testBit j=R q j start) (n : Nat) :
    ∀ j, j<w → (run w n x).testBit j=R q j (start+n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    intro j inside
    cases j with
    | zero =>
      rw [run,first w _ inside,ih _ inside,R_zero,R_zero]
    | succ j =>
      cases j with
      | zero =>
        have black : (run w n x).testBit 0=true := (ih 0 (by omega)).trans (R_zero _ _)
        rw [run,second w _ inside black,ih _ inside]
        rfl
      | succ j =>
        rw [run,interior w _ j inside,ih _ inside,ih _ (by omega),ih _ (by omega)] <;>
          exact (R_step q j (start+n)).symm

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The entire 12-bit normalized edge permutation has order dividing 64.
The exhaustive test ranges over 2,048 odd physical states. -/
theorem anchor_ground : ∀ x : Fin 4096, x.val.testBit 0=true →
    run 12 64 x.val=x.val := by decide +kernel

theorem anchor (q : Nat → Bool) (j : Nat) (inside : j<12) (t : Nat) :
    R q j (t+64)=R q j t := by
  let x := encode 12 (fun i => R q i t)
  have fit : x<4096 := encode_lt _ _
  have start (i : Nat) (hi : i<12) : x.testBit i=R q i t := encode_read _ _ _ hi
  have close := anchor_ground ⟨x,fit⟩ ((start 0 (by decide)).trans (R_zero _ _))
  have same := trace q t 12 x start 64 j inside
  change run 12 64 x=x at close
  rw [close,start j inside] at same
  exact same.symm

#print axioms encode_read
#print axioms trace
#print axioms anchor_ground
#print axioms anchor
end W51.PackedRightful
