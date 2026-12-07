module
prelude
public import RamseyPascalBlocks
public import Init.Data.Nat.Div.Lemmas
public import Init.Omega
public import Init.Data.AC

@[expose] public section

namespace Erdos77Pascal

/-- At eight copies per position, an eight-element block pays for the
same power of 16 that eight stages of the alteration estimate require. -/
theorem eightfold (P : Triangle) (full : 16^8 ≤ P.c 64 8)
    (tail : ∀ s, s<8 → 16^s ≤ 2*P.c (8*(s+1)) s) (r : Nat) :
    16^r ≤ 2*P.c (8*(r+1)) r := by
  have block (d s : Nat) (hs : s<8) : 16^(8*d+s) ≤ 2*P.c (8*((8*d+s)+1)) (8*d+s) := by
    induction d with
    | zero => simpa only [Nat.mul_zero, Nat.zero_add] using tail s hs
    | succ d ih =>
      have hsplit := two_blocks P (8*((8*d+s)+1)) (8*d+s) 64 8
      calc
        _ = 16^(8*d+s)*16^8 := by rw [←Nat.pow_add]; congr 1; omega
        _ ≤ (2*P.c (8*((8*d+s)+1)) (8*d+s))*P.c 64 8 := Nat.mul_le_mul ih full
        _ = 2*(P.c (8*((8*d+s)+1)) (8*d+s)*P.c 64 8) := by ac_rfl
        _ ≤ 2*P.c (8*((8*d+s)+1)+64) ((8*d+s)+8) := Nat.mul_le_mul_left _ hsplit
        _ = _ := by
          rw [show 8*((8*d+s)+1)+64=8*((8*(d+1)+s)+1) by omega,
              show (8*d+s)+8=8*(d+1)+s by omega]
  have h := block (r/8) (r%8) (by omega)
  simpa only [show 8*(r/8)+r%8=r by omega] using h

/-- Doubling the ground set repeatedly multiplies each b-element sample
count by at least 2^b at each step. -/
theorem dyadic_lift (P : Triangle) (a b r : Nat) (h : b^r ≤ 2*P.c a r) (j : Nat) :
    (2^j*b)^r ≤ 2*P.c (2^j*a) r := by
  induction j with
  | zero => simpa only [Nat.pow_zero, Nat.one_mul] using h
  | succ j ih =>
    have h2 := two_lifts P (2^j*a) r
    calc
      _ = 2^r*(2^j*b)^r := by rw [←Nat.mul_pow, Nat.pow_succ]; congr 1; ac_rfl
      _ ≤ 2^r*(2*P.c (2^j*a) r) := Nat.mul_le_mul_left _ ih
      _ = 2*(2^r*P.c (2^j*a) r) := by ac_rfl
      _ ≤ 2*P.c (2*(2^j*a)) r := Nat.mul_le_mul_left _ h2
      _ = _ := by
        have e : 2*(2^j*a) = 2^(j+1)*a := by rw [Nat.pow_succ]; ac_rfl
        exact congrArg (fun x => 2*P.c x r) e

end Erdos77Pascal

#print axioms Erdos77Pascal.eightfold
#print axioms Erdos77Pascal.dyadic_lift
