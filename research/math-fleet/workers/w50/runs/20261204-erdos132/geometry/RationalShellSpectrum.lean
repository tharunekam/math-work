namespace Erdos132.RationalShell
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Unit-circle chord rotations in the shared spectrum. The identity is included. -/
def exceptional (period j : Nat) : Bool :=
  (12*j) % period == 0 ||
    ((10*j) % period == 0 && (5*j) % period != 0 && (2*j) % period != 0)

def extraDirections (period : Nat) : Nat :=
  ((List.range period).filter fun j => !(exceptional period j)).length

theorem exceptional_cardinality :
    ((List.range 60).filter (exceptional 60)).length = 16 := by decide

theorem extras_in_small_subgroups :
    [13,14,15,16,17,18].map extraDirections = [12,12,12,12,16,12] := by decide

theorem subgroup_has_two_new_directions (h : Nat) (lower : 13 ≤ h) (upper : h ≤ 18) :
    2 < extraDirections h := by
  have hv : h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 ∨ h=18 := by omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- All candidate third sites in the exceptional spectrum relative to two anchors. -/
def exceptionalThirds (anchor : Nat) : List Nat :=
  (List.range 60).filter fun j =>
    exceptional 60 j && exceptional 60 ((j+60-anchor)%60)

theorem isolated_tenth_order_pairs :
    [6,18,42,54].map exceptionalThirds = [[0,6],[0,18],[0,42],[0,54]] := by decide

/-- A chord of order dividing one of the Mann moduli has exactly the following
nonrational candidate orders. Rational trace orders are 1,2,3,4 and 6. -/
theorem mann_order_candidates :
    ((List.range 211).filter fun n =>
      0 < n && (90 % n == 0 || 120 % n == 0 || 210 % n == 0) &&
        !([1,2,3,4,6].contains n)) =
      [5,7,8,9,10,12,14,15,18,20,21,24,30,35,40,42,45,60,70,90,105,120,210] := by
  decide

#print axioms exceptional_cardinality
#print axioms extras_in_small_subgroups
#print axioms subgroup_has_two_new_directions
#print axioms isolated_tenth_order_pairs
#print axioms mann_order_candidates

end Erdos132.RationalShell
