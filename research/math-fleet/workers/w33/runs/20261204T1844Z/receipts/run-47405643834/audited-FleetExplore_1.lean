import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
An explicit finite witness, not an optimality assertion.

Vertices are six-bit natural numbers. `outgoingMasks[s]` has bit `i` set
precisely when the increasing cube edge from `s` to `s + 2^i` is retained.
`maskCompatible` checks that every retained direction is absent from `s`.
`squareFreeCheck` checks every increasing two-dimensional cube face.
`survivingPathCount` enumerates all permutations of the six coordinates.

These declarations certify the finite encoding. A separate bridge from the
encoding to `SimpleGraph (Fin 6 → Bool)` is needed before reusing the witness
as a graph-theoretic theorem. No maximum-path claim is made.
-/

namespace MathFleet.W33.GeodesicWitness6

def outgoingMasks : List Nat :=
  [63, 6, 12, 52, 32, 56, 56, 40, 37, 18, 49, 36, 49, 2, 1, 16,
   13, 38, 4, 12, 34, 40, 9, 32, 38, 38, 5, 32, 33, 2, 1, 32,
   19, 20, 21, 24, 24, 10, 9, 16, 3, 6, 20, 20, 3, 16, 16, 0,
   12, 10, 12, 4, 11, 2, 8, 8, 3, 4, 1, 4, 1, 2, 1, 0]

def edge (s i : Nat) : Bool :=
  (outgoingMasks.getD s 0).testBit i

def maskCompatible : Bool :=
  (List.range 64).all fun s =>
    (List.range 6).all fun i => !(edge s i && s.testBit i)

def squareFreeCheck : Bool :=
  (List.range 64).all fun s =>
    (List.range 6).all fun i =>
      (List.range 6).all fun j =>
        if decide (i < j) && !(s.testBit i) && !(s.testBit j) then
          !(edge s i && edge s j && edge (s + 2 ^ i) j && edge (s + 2 ^ j) i)
        else true

def survives (order : List Nat) : Bool :=
  (order.foldl (fun state i =>
    (state.1 + 2 ^ i, state.2 && edge state.1 i)) (0, true)).2

def survivingPathCount : Nat :=
  ((List.range 6).permutations.filter survives).length

theorem outgoingMasks_length : outgoingMasks.length = 64 := by decide +kernel

theorem maskCompatible_eq_true : maskCompatible = true := by decide +kernel

theorem squareFreeCheck_eq_true : squareFreeCheck = true := by decide +kernel

theorem survivingPathCount_eq_73 : survivingPathCount = 73 := by
  have h := List.permutations_perm_permutations' (List.range 6)
  calc
    survivingPathCount = ((List.range 6).permutations'.filter survives).length :=
      (h.filter survives).length_eq
    _ = 73 := by decide +kernel

end MathFleet.W33.GeodesicWitness6
#print "FLEET_AUDIT_b82a997ded99354936526b71e4722487"
#print axioms _root_.MathFleet.W33.GeodesicWitness6.outgoingMasks_length
#print "FLEET_AUDIT_9f71928324a98afdc36a8447a75905c3"
#print axioms _root_.MathFleet.W33.GeodesicWitness6.maskCompatible_eq_true
#print "FLEET_AUDIT_690773503dd6d75c3ddee660d84b9d9d"
#print axioms _root_.MathFleet.W33.GeodesicWitness6.squareFreeCheck_eq_true
#print "FLEET_AUDIT_0e6380c45814c9a307b6091fa8abc007"
#print axioms _root_.MathFleet.W33.GeodesicWitness6.survivingPathCount_eq_73
