prelude
import RamseyPaleyTensor

namespace Erdos77PaleySquare

open Erdos77PaleyBase Erdos77PaleyTensor

def cycle : List Nat := [4,6,9,10,12,14]
def A := fiber 2
def B := fiber 7
def cycleEdges : List Nat := [9,1,3,4,6]

def mass (X Y : List Nat) (f : Nat → Nat → Nat) :=
  total X (fun x => total Y (f x))

def SquareCap (f : Nat → Nat → Nat) : Prop :=
  ∀ i j : Nat, i < 10 → j < 10 → mass (fiber i) (fiber j) f ≤ 1

private theorem partition (f : Nat → Nat) :
    total outside f = total cycle f + total A f + total B f := by
  change (f 2 + (f 4 + (f 5 + (f 6 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + 0)))))))))))) = (f 4 + (f 6 + (f 9 + (f 10 + (f 12 + (f 14 + 0)))))) + (f 2 + (f 5 + (f 16 + 0))) + (f 11 + (f 13 + (f 15 + 0)))
  omega

private theorem cycle_cap (K : Nat) (f : Nat → Nat)
    (h : ∀ i, i ∈ cycleEdges → total (fiber i) f ≤ K) :
    total cycle f ≤ 5*K/2 := by
  have h9 := h 9 (by decide +kernel)
  change (f 6 + (f 9 + (f 16 + 0))) ≤ K at h9
  have h1 := h 1 (by decide +kernel)
  change (f 6 + (f 10 + (f 14 + 0))) ≤ K at h1
  have h3 := h 3 (by decide +kernel)
  change (f 10 + (f 12 + (f 14 + 0))) ≤ K at h3
  have h4 := h 4 (by decide +kernel)
  change (f 4 + (f 12 + (f 13 + 0))) ≤ K at h4
  have h6 := h 6 (by decide +kernel)
  change (f 4 + (f 9 + (f 16 + 0))) ≤ K at h6
  change (f 4 + (f 6 + (f 9 + (f 10 + (f 12 + (f 14 + 0)))))) ≤ 5*K/2
  omega

private theorem edge_ok (i : Nat) (hi : i ∈ cycleEdges) : i < 10 :=
  of_decide_eq_true (List.all_eq_true.mp (show cycleEdges.all (fun i => decide (i<10)) = true by
    decide +kernel) i hi)

private theorem split_right (X : List Nat) (f : Nat → Nat → Nat) :
    mass X outside f = mass X cycle f + mass X A f + mass X B f := by
  calc
    _ = total X (fun x => total cycle (f x) + total A (f x) + total B (f x)) :=
      congrArg (total X) (funext (fun x => partition (f x)))
    _ = _ := by rw [total_add, total_add]; rfl

/-- Five pentagon-pentagon points, two for each of four mixed pieces, and
one for each of four isolate-isolate pieces. The bound applies also to
arbitrary nonnegative integer multiplicities on the actual outsiders. -/
theorem square_upper (f : Nat → Nat → Nat) (cap : SquareCap f) :
    mass outside outside f ≤ 17 := by
  have right (i : Nat) (hi : i < 10) : mass (fiber i) cycle f ≤ 2 := by
    let g (y : Nat) := total (fiber i) (fun x => f x y)
    have col (j) (hj : j ∈ cycleEdges) : total (fiber j) g ≤ 1 := by
      rw [show total (fiber j) g = mass (fiber i) (fiber j) f from
        total_comm (fiber j) (fiber i) (fun y x => f x y)]
      exact cap i j hi (edge_ok j hj)
    have hg := cycle_cap 1 g col
    rw [show mass (fiber i) cycle f = total cycle g from total_comm (fiber i) cycle f]
    exact hg
  have left (j : Nat) (hj : j < 10) : mass cycle (fiber j) f ≤ 2 :=
    cycle_cap 1 _ (fun i hi => cap i j (edge_ok i hi) hj)
  have cc : mass cycle cycle f ≤ 5 :=
    cycle_cap 2 _ (fun i hi => right i (edge_ok i hi))
  have ca := left 2 (by decide)
  have cb := left 7 (by decide)
  have ac := right 2 (by decide)
  have bc := right 7 (by decide)
  have aa := cap 2 2 (by decide) (by decide)
  have ab := cap 2 7 (by decide) (by decide)
  have ba := cap 7 2 (by decide) (by decide)
  have bb := cap 7 7 (by decide) (by decide)
  change mass cycle A f ≤ 2 at ca
  change mass cycle B f ≤ 2 at cb
  change mass A cycle f ≤ 2 at ac
  change mass B cycle f ≤ 2 at bc
  change mass A A f ≤ 1 at aa
  change mass A B f ≤ 1 at ab
  change mass B A f ≤ 1 at ba
  change mass B B f ≤ 1 at bb
  have whole : mass outside outside f = mass cycle outside f + mass A outside f + mass B outside f :=
    partition _
  rw [whole, split_right, split_right, split_right]
  omega

end Erdos77PaleySquare

#print axioms Erdos77PaleySquare.square_upper
