prelude
import FiniteReturn64
import ArbitraryReturn
import FrontierDebt

namespace Rule30UniformBase
open Rule30FiniteReturn (tick run return64)
open Rule30GeneralFrontiers (Dynamics Records increasing after_unit)

private def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2^n*(f n).toNat+pack f n

private theorem pack_spec (f : Nat → Bool) (n : Nat) :
    pack f n<2^n ∧ ∀i,i<n → (pack f n).testBit i=f i := by
  induction n with
  | zero => exact ⟨by decide,by intro i hi; omega⟩
  | succ n ih =>
    constructor
    · rw [pack,Nat.pow_succ]
      cases h:f n <;> simp [h] <;> omega
    · intro i hi
      rw [pack,Nat.testBit_two_pow_mul_add _ ih.1]
      by_cases lo:i<n
      · simpa [lo] using ih.2 i lo
      · have e:i=n:=by omega
        subst i
        cases h:f n <;> simp [h,Nat.testBit_zero]

private theorem three (i : Nat) : (3:Nat).testBit i=decide (i<2) := by
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ j => simp [Nat.testBit_succ]

private theorem bit_tick (w i : Nat) (small:i<11) :
    (tick w).testBit i=(w.testBit i ^^ (((decide (1≤i) && w.testBit (i-1)) ||
      (decide (2≤i) && w.testBit (i-2))) || decide (i<2))) := by
  change ((w ^^^ ((w <<< 1) ||| (w <<< 2) ||| 3))%2^11).testBit i=_
  simp only [Nat.testBit_mod_two_pow,small,decide_true,Bool.true_and,Nat.testBit_xor,
    Nat.testBit_or,Nat.testBit_shiftLeft,three]

private def represents (R : Nat → Nat → Bool) (t w : Nat) :=
  ∀i,i<11 → w.testBit i=R (i+1) t

private theorem update {R} (rule : Dynamics R) (t w : Nat) (h:represents R t w) :
    represents R (t+1) (tick w) := by
  intro i hi
  rw [bit_tick w i hi]
  cases i with
  | zero => simp [rule.first, h 0 (by decide)]
  | succ i =>
    cases i with
    | zero => simp [rule.tick 0,rule.edge, h 1 (by decide)]
    | succ j =>
      have a : 1≤j+2:=by omega
      have b : 2≤j+2:=by omega
      have c : ¬j+2<2:=by omega
      rw [rule.tick (j+1)]
      simp [a,b,c,h (j+2) hi,h (j+1) (by omega),h j (by omega)]

private theorem iterated {R} (rule : Dynamics R) (n t w : Nat)
    (rep:represents R t w) : represents R (t+n) (run n w) := by
  induction n generalizing t w with
  | zero => exact rep
  | succ n ih =>
    have h:=ih (t+1) (tick w) (update rule t w rep)
    simpa only [run,show t+(n+1)=t+1+n by omega] using h

/-- The entire prefix through offset eleven returns after 64 ticks from every
starting time in every normalized right-moving Rule 30 orbit. -/
theorem every_prefix {R} (rule : Dynamics R) (t i : Nat) (small:i≤11) :
    R i (t+64)=R i t := by
  cases i with
  | zero => rw [rule.edge,rule.edge]
  | succ i =>
    let f (j : Nat):=R (j+1) t
    have packed:=pack_spec f 11
    have rep:represents R t (pack f 11):=packed.2
    have later:=iterated rule 64 t (pack f 11) rep
    have eq:=return64 (pack f 11) packed.1
    have z:=later i (by omega)
    rw [eq,rep i (by omega)] at z
    exact z.symm

theorem base {R a} (rule : Dynamics R) (records : Records R a) : 12≤a 6 := by
  apply Classical.byContradiction
  intro bad
  have eq:=every_prefix rule 0 (a 6) (by omega)
  exact records.differs 6 eq

theorem through70 {R a} (rule : Dynamics R) (records : Records R a) (s : Nat)
    (lo : 6≤s) (hi : s≤70) : 2*s≤a s+1 := by
  have result:=Rule30FrontierDebt.extend a (increasing rule records) (after_unit rule records)
    6 7 0 0 (by decide)
    (fun i l u=>by have eq:i=6:=by omega; rw [eq]; have q:=base rule records; omega)
    s lo (by omega)
  simpa using result

theorem next_range {R a} (rule : Dynamics R) (records : Records R a) (s : Nat)
    (lo : 6≤s) (hi : s<71+2^70) : 2*s≤a s+2 := by
  have result:=Rule30FrontierDebt.extend a (increasing rule records) (after_unit rule records)
    6 71 0 1 (by decide) (fun i l u=>by simpa using through70 rule records i l (by omega))
    s lo hi
  simpa using result

/-- The all-row finite lower estimate yields a uniform prefix return even for
globally periodic infinite initial rows. -/
theorem all_through70 {R} (rule : Dynamics R) (s j t : Nat)
    (lo : 6≤s) (hi : s≤70) (lower : j+1<2*s) : R j (t+2^s)=R j t := by
  apply Rule30ArbitraryReturn.transfer s j _ R rule t
  intro Y h a rec
  have bound:=through70 h rec s lo hi
  omega

theorem all_next_range {R} (rule : Dynamics R) (s j t : Nat)
    (lo : 6≤s) (hi : s<71+2^70) (lower : j+2<2*s) : R j (t+2^s)=R j t := by
  apply Rule30ArbitraryReturn.transfer s j _ R rule t
  intro Y h a rec
  have bound:=next_range h rec s lo hi
  omega

end Rule30UniformBase
#print axioms Rule30UniformBase.every_prefix
#print axioms Rule30UniformBase.base
#print axioms Rule30UniformBase.through70
#print axioms Rule30UniformBase.next_range
#print axioms Rule30UniformBase.all_through70
#print axioms Rule30UniformBase.all_next_range
