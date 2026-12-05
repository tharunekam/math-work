import TwoStepTransfer
import WeightedSharp

namespace TwoStepSharp
open Rule30WeightedSharp

def atWhite (i : Int) (t : Nat) : Nat := TwoStepTransfer.white (lattice t i)

theorem at_periodic (i : Int) (m r : Nat) : atWhite i (10*m+r) = atWhite i r := by
  have h : lattice (10*m+r) i = lattice r i := cell_congr (by omega) rfl
  simp only [atWhite,h]

theorem tally_as_count (i : Int) (n : Nat) : tally (atWhite i) n =
    TwoStepTransfer.count TwoStepTransfer.white lattice i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tally (atWhite i) n + atWhite i n = _ + _
    exact congrArg (fun q => q+atWhite i n) ih

theorem counts_ten : tally (atWhite 30) 10 = 1 ∧ tally (atWhite 32) 10 = 6 := by decide

theorem large_counts (m : Nat) :
    TwoStepTransfer.count TwoStepTransfer.white lattice 30 (10*m)=m ∧
    TwoStepTransfer.count TwoStepTransfer.white lattice 32 (10*m)=6*m := by
  rw [←tally_as_count,←tally_as_count,tally_ten _ (at_periodic _) m,
    tally_ten _ (at_periodic _) m,counts_ten.1,counts_ten.2]
  constructor <;> omega

/-- Any rational coefficient a/b, even allowing arbitrary fixed additive slack,
must be at least six. The witness is a genuine whole-line periodic orbit. -/
theorem coefficient_optimal (a b C : Nat) (h : ∀ n,
    b * TwoStepTransfer.count TwoStepTransfer.white lattice 32 n ≤
      a * TwoStepTransfer.count TwoStepTransfer.white lattice 30 n + C) : 6*b≤a := by
  have hz := h (10*(C+1))
  rw [(large_counts _).1, (large_counts _).2] at hz
  have eq : (6*b)*(C+1) = b*(6*(C+1)) := by rw [Nat.mul_comm 6 b, Nat.mul_assoc]
  rw [←eq] at hz
  by_cases he : a+1≤6*b
  · have hm := Nat.mul_le_mul_right (C+1) he
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  · omega

def seed (i : Int) : Bool := decide (i= -10 ∨ i= -8 ∨ i= -6 ∨ i= -4 ∨
  i= -2 ∨ i=0 ∨ i=1 ∨ i=3 ∨ i=6)

def finiteOrbit : Nat → Int → Bool
  | 0 => seed
  | t+1 => fun i => TwoStepTransfer.rule (finiteOrbit t (i-1)) (finiteOrbit t i) (finiteOrbit t (i+1))

theorem finite_update (t : Nat) (i : Int) :
    finiteOrbit (t+1) i = TwoStepTransfer.rule (finiteOrbit t (i-1)) (finiteOrbit t i)
      (finiteOrbit t (i+1)) := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem nine_steps : TwoStepTransfer.count TwoStepTransfer.white finiteOrbit 0 9 = 0 ∧
    TwoStepTransfer.count TwoStepTransfer.white finiteOrbit 2 9 = 7 := by decide

theorem offset_optimal (a C : Nat) (h : ∀ n,
    TwoStepTransfer.count TwoStepTransfer.white finiteOrbit 2 n ≤
      a * TwoStepTransfer.count TwoStepTransfer.white finiteOrbit 0 n + C) : 7≤C := by
  have h0 := h 9
  rw [nine_steps.1,nine_steps.2] at h0
  omega

theorem reverse_period_counts :
    tally (atWhite 20) 10 = 4 ∧ tally (atWhite 22) 10 = 2 := by decide

theorem reverse_counts (m : Nat) : tally (atWhite 20) (10*m) = 4*m ∧
    tally (atWhite 22) (10*m)=2*m := by
  rw [tally_ten _ (at_periodic _) m,tally_ten _ (at_periodic _) m,
    reverse_period_counts.1,reverse_period_counts.2]
  constructor <;> omega

theorem reverse_coefficient_optimal (a b C : Nat)
    (h : ∀ n, b*tally (atWhite 20) n ≤ a*tally (atWhite 22) n+C) : 2*b≤a := by
  have hz := h (10*(C+1))
  rw [(reverse_counts _).1, (reverse_counts _).2] at hz
  have h1 : (2*b)*(2*(C+1)) = b*(4*(C+1)) := by
    rw [Nat.mul_comm 2 b,Nat.mul_assoc,←Nat.mul_assoc 2 2 (C+1)]
  rw [←h1] at hz
  by_cases he : a+1≤2*b
  · have hm := Nat.mul_le_mul_right (2*(C+1)) he
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega
  · omega

theorem reverse_offset_witness :
    tally (fun t => atWhite 1 (7+t)) 2 = 2 ∧ tally (fun t => atWhite 3 (7+t)) 2 = 0 := by decide

theorem reverse_offset_optimal (a C : Nat)
    (h : ∀ n t, tally (fun k => atWhite 1 (t+k)) n ≤
      a*tally (fun k => atWhite 3 (t+k)) n+C) : 2≤C := by
  have e := h 2 7
  rw [reverse_offset_witness.1,reverse_offset_witness.2] at e
  omega

end TwoStepSharp
#print axioms TwoStepSharp.large_counts
#print axioms TwoStepSharp.coefficient_optimal
#print axioms TwoStepSharp.finite_update
#print axioms TwoStepSharp.nine_steps
#print axioms TwoStepSharp.offset_optimal
#print axioms TwoStepSharp.reverse_coefficient_optimal
#print axioms TwoStepSharp.reverse_offset_optimal

