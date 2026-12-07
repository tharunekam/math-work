import Mathlib

namespace Erdos132.DiamondProfiles

structure Profile where
  i : Nat
  j : Nat
  k : Nat
  l : Nat
deriving DecidableEq, Repr

def profiles : List Profile := do
  let i ← [0, 1, 2]
  let j ← [0, 1, 2]
  let k ← [0, 1, 2]
  let l ← [0, 1, 2]
  if i ≤ j ∧ k ≤ l then pure ⟨i, j, k, l⟩ else []

def coefficient (h : Profile) (n : Nat) : Int :=
  (if h.i = n then 1 else 0) + (if h.j = n then 1 else 0) -
    (if h.k = n then 1 else 0) - (if h.l = n then 1 else 0)

def weight (h : Profile) : Nat :=
  (if h.i = h.j then 1 else 2) * (if h.k = h.l then 1 else 2)

def level (b c : Int) (i : Nat) : Int :=
  if i = 0 then 0 else if i = 1 then b else c

def offset (b c d : Int) (h : Profile) : Int :=
  let v := level b c
  (v h.j - v h.i)^2 + 3*(v h.l - v h.k)^2 + 9*d^2 - 6*d*(v h.i + v h.j)

def fits (b c d r : Int) (h : Profile) : Bool :=
  decide (coefficient h 1 * b + coefficient h 2 * c = d ∧
    offset b c d h = r ∧ 0 < r ∧ r + 12*d*c < 36*d^2 ∧
    r ≠ 12*d^2 ∧ r + 12*d*b ≠ 12*d^2 ∧ r + 12*d*c ≠ 12*d^2)

def capacity (b c d r : Int) : Nat :=
  ((profiles.filter (fits b c d r)).map weight).sum

/-- At least one of the realized profiles supplies the common offset. -/
def gridCell (b c d : Int) : Bool :=
  profiles.all fun h =>
    let r := offset b c d h
    if fits b c d r h then
      decide (capacity b c d r < 6 ∨ (b=d ∧ c=2*d ∧ r=4*d^2))
    else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem independent_grid :
    ([1,2,3,4,5,6,7,8] : List Int).all (fun d =>
      ([1,2,3,4] : List Int).all (fun b =>
        ([1,2,3,4] : List Int).all (fun c =>
          if b < c then gridCell b c d else true))) = true := by decide

def sameRow (p q : Profile) : Bool :=
  decide (coefficient p 1 = coefficient q 1 ∧ coefficient p 2 = coefficient q 2)

def rowMass (p : Profile) : Nat :=
  ((profiles.filter (sameRow p)).map weight).sum

def unitRows : List (Int × Int) := [(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]

theorem parallel_rows :
    profiles.all (fun h => decide (coefficient h 1 = 0 ∧ coefficient h 2 = 0 ∨
      rowMass h < 6 ∨ (coefficient h 1, coefficient h 2) ∈ unitRows)) = true := by decide

/-- Cramer's rule for two physical profile rows. -/
theorem row_elimination {a b c d u v : ℝ} (e : a*u+b*v=1) (f : c*u+d*v=1) :
    (a*d-b*c)*u=d-b ∧ (a*d-b*c)*v=a-c := by
  constructor
  · linear_combination d*e - b*f
  · linear_combination a*f - c*e

/-- The common mean of the two long-tip spokes gives this identity when
the long pair replaces one occurrence of t by t+1. -/
theorem parallel_observer {c t : ℝ}
    (h : (c+t+1)/2 = (c-t-1)^2/12 + (c-t)^2/4 + 3/4) :
    3*t=(c-t-1)^2 := by
  linear_combination 3*h

theorem parallel_palette {c t : ℝ} (third : c≠t)
    (first : 3*t=(t-t-1)^2) (other : 3*t=(c-t-1)^2) :
    t=1/3 ∧ c=t+2 := by
  have ht : t=1/3 := by nlinarith [first]
  have h : (c-t)*(c-t-2)=0 := by nlinarith [other, ht]
  refine ⟨ht, ?_⟩
  rcases mul_eq_zero.mp h with z | z
  · exact (third (sub_eq_zero.mp z)).elim
  · linarith

#print axioms independent_grid
#print axioms parallel_rows
#print axioms row_elimination
#print axioms parallel_observer
#print axioms parallel_palette

end Erdos132.DiamondProfiles
