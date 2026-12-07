prelude
import ImpulseRank
import SeedFluxBasics

namespace Rule30FullWindow

open Rule30PairFlux (Word total boundary pair)
open Rule30WindowDefect (wrap impulse)
open Rule30Flux16 (mask)
open Rule30SeedFlux (bit)
open Rule30ImpulseRank (fold image)

/-- A window of true moving columns, with two exterior columns at indices zero and one. -/
def sample (T j i : Nat) := bit 1 (T+i) ((j:Int)-2)
def width (T : Nat) := 2*(T+16)+3
def changes (T j : Nat) := sample T (j+2) 0 ^^ sample T (j+2) 16
def pairs (T h t : Nat) :=
  total (fun j => mask (h+j) (pair (wrap (sample T (j+1))) (wrap (sample T (j+2)))) t) (width T)

private theorem tick (T j i : Nat) :
    sample T (j+2) (i+1)=(sample T j i ^^ (sample T (j+1) i || sample T (j+2) i)) := by
  unfold sample
  rw [show T+(i+1)=T+i+1 by omega,Rule30SeedFlux.bit_tick]
  rw [show ((j+2:Nat):Int)-2-2=(j:Int)-2 by omega,
      show ((j+2:Nat):Int)-2-1=((j+1:Nat):Int)-2 by omega]

theorem right_blank (n : Nat) (z : Int) (hz : 2*(n:Int)<z) : bit 1 n z=false := by
  induction n generalizing z with
  | zero =>
    change Rule30Packed.read 1 z=false
    rw [Rule30Packed.read_singleton,decide_eq_false (by omega : z≠0)]
  | succ n ih =>
    rw [Rule30SeedFlux.bit_tick,ih (z-2) (by omega),ih (z-1) (by omega),ih z (by omega)]
    rfl

private theorem left_word (T j : Nat) (hj : j<2) : wrap (sample T j)=(fun _ => false) := by
  funext s
  unfold wrap sample bit Rule30Packed.read
  rw [if_neg (show ¬ 0≤(j:Int)-2 by omega)]

private theorem right_word (T j : Nat) (hj : width T≤j) : wrap (sample T j)=(fun _ => false) := by
  funext s
  apply right_blank
  have bound : s%16<16 := Nat.mod_lt _ (by decide)
  unfold width at hj
  omega

private theorem mask_zero (a t : Nat) : mask a (fun _=>false) t=false := by
  unfold mask
  have z (n : Nat) : Rule30Flux16.sum (fun _=>false) n=false := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Rule30Flux16.sum,ih]; rfl
  exact z 16

private theorem boundary_zero (a j t : Nat) (A : Nat → Word)
    (zero0 : A j=fun _=>false) (zero1 : A (j+1)=fun _=>false) :
    boundary mask a j A t=false := by
  unfold boundary
  rw [zero0,zero1,mask_zero,mask_zero]
  rfl

/-- For every actual singleton start age, the whole Green sum of adjacent black pairs
through its 16 successive rows is determined by the folded changes of its two boundary rows. -/
theorem whole (T h t : Nat) :
    pairs T h t=(image (fold (changes T) h (width T))).testBit (t%8) := by
  let A j := wrap (sample T j)
  let B j := pair (A (j+1)) (A (j+2))
  have src (j : Nat) := Rule30WindowDefect.left_source (sample T) j (fun i _=>tick T j i)
  have eq:=Rule30WindowDefect.corrected A B (changes T) h (width T) t (fun j _=>src j)
  have z0 := boundary_zero h 0 t A (left_word T 0 (by decide)) (left_word T 1 (by decide))
  have z1 := boundary_zero h (width T) t A (right_word T _ (by omega)) (right_word T _ (by omega))
  unfold pairs
  change total (fun j=>mask (h+j) (B j) t) (width T)=_
  rw [eq,z0,z1,Bool.xor_self,Bool.false_xor,Rule30ImpulseRank.all_impulses]

/-- The sixteen output phases of the full true window occur in equal pairs eight apart. -/
theorem period_eight (T h t : Nat) : pairs T h (t+8)=pairs T h t := by
  rw [whole,whole,Nat.add_mod_right]

end Rule30FullWindow
#print axioms Rule30FullWindow.whole
#print axioms Rule30FullWindow.period_eight
