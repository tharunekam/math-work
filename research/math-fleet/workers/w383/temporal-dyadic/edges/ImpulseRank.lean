prelude
import WindowDefect
import Init.Data.Nat.Bitwise.Lemmas

namespace Rule30ImpulseRank

open Rule30PairFlux (total)
open Rule30WindowDefect (impulse)
open Rule30Flux16 (mask)

/-- A changed column occupies one reflection class modulo 16. The antipodal class is silent. -/
def charge (a : Nat) (d : Bool) : Nat :=
  let r := a%16
  let b := min r ((16-r)%16)
  if d && decide (b<8) then 2^b else 0

/-- The eight columns of the exact impulse matrix in chronological bit order. -/
def column : Nat → Nat
  | 0 => 255
  | 1 => 162
  | 2 => 12
  | 3 => 168
  | 4 => 240
  | 5 => 32
  | 6 => 192
  | 7 => 128
  | _ => 0

def pack (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pack x n ^^^ (if x.testBit n then column n else 0)

def image (x : Nat) := pack x 8

private theorem packed_add (x y n : Nat) :
    pack (x ^^^ y) n = pack x n ^^^ pack y n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,ih,Nat.testBit_xor]
    apply Nat.eq_of_testBit_eq
    intro i
    cases x.testBit n <;> cases y.testBit n <;>
      simp only [Bool.xor_self,Bool.false_xor,Bool.true_xor,Bool.not_false,
        Bool.false_eq_true,if_true,if_false,Nat.testBit_xor,Nat.zero_testBit] <;>
      cases (pack x n).testBit i <;> cases (pack y n).testBit i <;> cases (column n).testBit i <;> rfl

private theorem finite_image : ∀ a t : Fin 16, ∀ d : Bool,
    mask a (impulse d) t = (image (charge a d)).testBit (t.val%8) := by
  decide +kernel

theorem impulse_image (a t : Nat) (d : Bool) :
    mask a (impulse d) t = (image (charge a d)).testBit (t%8) := by
  have p := finite_image ⟨a%16,Nat.mod_lt _ (by decide)⟩ ⟨t%16,Nat.mod_lt _ (by decide)⟩ d
  have norm : (t%16)%8=t%8 := by omega
  simpa only [mask,Rule30Flux16.coeff,Rule30Flux16.coord,charge,Nat.mod_mod,norm] using p

def fold (D : Nat → Bool) (h : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => fold D h n ^^^ charge (h+n) (D n)

/-- Every true defect word of an arbitrary-width strip has only eight independent phase bits. -/
theorem all_impulses (D : Nat → Bool) (h n t : Nat) :
    total (fun j => mask (h+j) (impulse (D j)) t) n =
      (image (fold D h n)).testBit (t%8) := by
  induction n with
  | zero =>
    have z : image 0=0 := by decide +kernel
    simp only [total,fold,z,Nat.zero_testBit]
  | succ n ih =>
    rw [total,ih,impulse_image,fold]
    simp only [image,packed_add,Nat.testBit_xor]

private theorem finite_kernel : ∀ x : Fin 256, (image x.val=0) = (x.val=0) := by
  decide +kernel

theorem rank_eight_zero (x : Nat) (hx : x<256) : image x=0 ↔ x=0 :=
  Iff.of_eq (finite_kernel ⟨x,hx⟩)

theorem period_eight (D : Nat → Bool) (h n t : Nat) :
    total (fun j => mask (h+j) (impulse (D j)) (t+8)) n =
    total (fun j => mask (h+j) (impulse (D j)) t) n := by
  rw [all_impulses,all_impulses,Nat.add_mod_right]

end Rule30ImpulseRank
#print axioms Rule30ImpulseRank.impulse_image
#print axioms Rule30ImpulseRank.all_impulses
#print axioms Rule30ImpulseRank.rank_eight_zero
#print axioms Rule30ImpulseRank.period_eight
