import Mathlib

namespace W163.EvenColorFocus

def signBit : Bool → ℤ
  | false => 1
  | true => -1

-- The two coordinates are the signed sums over even and odd sublists.
-- The recurrence is the exact partition according to the first bit.
def splitSums : List Bool → ℤ × ℤ
  | [] => (1, 0)
  | b :: bs =>
    ((splitSums bs).1 + signBit b * (splitSums bs).2,
      (splitSums bs).2 + signBit b * (splitSums bs).1)

def plusProduct : List Bool → ℤ
  | [] => 1
  | b :: bs => (1 + signBit b) * plusProduct bs

def minusProduct : List Bool → ℤ
  | [] => 1
  | b :: bs => (1 - signBit b) * minusProduct bs

theorem splitPlus (xs : List Bool) :
    (splitSums xs).1 + (splitSums xs).2 = plusProduct xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [splitSums, plusProduct, signBit] <;> linarith

theorem splitMinus (xs : List Bool) :
    (splitSums xs).1 - (splitSums xs).2 = minusProduct xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [splitSums, minusProduct, signBit] <;> linarith

theorem plusProduct_eq (xs : List Bool) :
    plusProduct xs =
      if xs.all (fun b => !b) then (2 : ℤ) ^ xs.length else 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> cases h : bs.all (fun b => !b) <;>
      simp [plusProduct, signBit, ih, h, List.all, pow_succ] <;> ring

theorem minusProduct_eq (xs : List Bool) :
    minusProduct xs =
      if xs.all id then (2 : ℤ) ^ xs.length else 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> cases h : bs.all id <;>
      simp [minusProduct, signBit, ih, h, List.all, pow_succ] <;> ring

-- Arbitrary-length exact even Fourier identity, including the empty
-- list convention (both products equal 1 when xs=[]).
theorem evenOnly (xs : List Bool) :
    2 * (splitSums xs).1 =
      (if xs.all (fun b => !b) then (2 : ℤ) ^ xs.length else 0) +
      (if xs.all id then (2 : ℤ) ^ xs.length else 0) := by
  calc
    2 * (splitSums xs).1 = plusProduct xs + minusProduct xs := by
      linarith [splitPlus xs, splitMinus xs]
    _ = _ := by rw [plusProduct_eq, minusProduct_eq]

#print axioms W163.EvenColorFocus.splitPlus
#print axioms W163.EvenColorFocus.splitMinus
#print axioms W163.EvenColorFocus.plusProduct_eq
#print axioms W163.EvenColorFocus.minusProduct_eq
#print axioms W163.EvenColorFocus.evenOnly

end W163.EvenColorFocus
