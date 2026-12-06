import W51SponsorTwoSidedPopulation

/-! A packed triangular light-cone evaluator for arbitrary initial
configurations. The kernel correctness proof uses the Rule 30 truth table. -/
namespace W51.SponsorTwoSidedPacked

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundary.IntegerForm (iter)
open Rule30PeriodTwoWidth13 (enc testBit_enc)
open W51.SponsorTwoSidedPopulation (config Pass)

def shrink (z : Nat) := z ^^^ ((z >>> 1) ||| (z >>> 2))

theorem bit_shrink (z i : Nat) : (shrink z).testBit i=
    rule (z.testBit i) (z.testBit (i+1)) (z.testBit (i+2)) := by
  simp [shrink,rule,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_comm]

theorem triangle (z N : Nat) (x : Int → Bool) (west : Int)
    (initial : ∀ i, i<N → z.testBit i=x (west+i)) (t i : Nat) (room : i+2*t<N) :
    (iter shrink t z).testBit i=evol x t (west+i+t) := by
  induction t generalizing i with
  | zero => simpa [iter,evol] using initial i (by omega)
  | succ t ih =>
    rw [iter,bit_shrink,ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega),evol]
    congr 2 <;> omega

def atCenter (center : Bool) (y h : Nat) : Bool :=
  let z := enc (fun i : Nat => config center y (-(h:Int)+i)) (2*h+1)
  (iter shrink h z).testBit 0

theorem atCenter_eq (center : Bool) (y h : Nat) :
    atCenter center y h=evol (config center y) h 0 := by
  let x := config center y
  let z := enc (fun i : Nat => x (-(h:Int)+i)) (2*h+1)
  have start (i : Nat) (inside : i<2*h+1) : z.testBit i=x (-(h:Int)+i) := by
    simp [z,testBit_enc,inside]
  have eq := triangle z _ x (-(h:Int)) start h 0 (by omega)
  simpa only [atCenter,z,x,Int.natCast_zero,Int.add_zero,show -(h:Int)+h=0 by omega] using eq

def agrees (b : Nat → Bool) (y h : Nat) :=
  (List.range (h+1)).all fun t => atCenter (b 0) y t == b t

theorem agrees_iff (b : Nat → Bool) (y h : Nat) : agrees b y h=true ↔ Pass b y h := by
  simp only [agrees,List.all_eq_true,List.mem_range,beq_iff_eq,atCenter_eq,Pass]
  exact ⟨fun ok t small => ok t (by omega),fun ok t small => ok t (by omega)⟩

#print axioms bit_shrink
#print axioms triangle
#print axioms atCenter_eq
#print axioms agrees_iff
end W51.SponsorTwoSidedPacked
