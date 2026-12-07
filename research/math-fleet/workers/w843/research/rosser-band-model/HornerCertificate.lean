import Std

namespace Fleet687.Rosser.Horner

def ceiling (x den : ℕ) : ℕ := (x+den-1)/den

def firstRank (D charge parity cost : ℕ) : ℕ :=
  let k := (5*D-(12*charge+5*cost))/(5*charge)+1
  k+(parity+k)%2

def cell (D unit j : ℕ) (previous : Array Nat) (index : ℕ) : ℕ :=
  let charge := j+1
  let den := 125*j
  let cost := index/2
  let parity := index%2
  let first := firstRank D charge parity cost
  let v := (List.range first).foldl (fun value offset =>
    let k := first-1-offset
    let pos := 2*(min D (cost+k*charge))+(parity+k)%2
    previous[pos]! + ceiling (139*value) (den*(k+1))) unit
  ceiling (v*den) (den-139)

def band (D unit j : ℕ) (previous : Array Nat) : Array Nat :=
  ((List.range (2*(D+1))).map (cell D unit j previous)).toArray

def run (D highest lowest bits : ℕ) : Array Nat :=
  (List.range (highest+1-lowest)).foldl (fun t k => band D (2^bits) (lowest+k) t)
    (Array.replicate (2*(D+1)) 0)

def roots (D highest lowest bits : ℕ) : Nat × Nat :=
  let t := run D highest lowest bits
  (t[0]!,t[1]!)

/-- Saturating a cost at the level leaves every future positive-charge gate unchanged. -/
theorem cap_gate (D s c k : Nat) (positive : 0<c) :
    (5*D < 5*(s+k*c)+12*c) ↔ (5*D < 5*(min s D+k*c)+12*c) := by
  by_cases below : s≤D
  · rw [Nat.min_eq_left below]
  · rw [Nat.min_eq_right (by omega : D≤s)]
    omega

theorem cap_successor (D s c k : Nat) :
    min (min s D+k*c) D = min (s+k*c) D := by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_original_models :
    roots 12 6 3 25 = (52989494,83017982) ∧
    roots 15 6 3 25 = (52989494,40797930) ∧
    roots 18 6 3 25 = (45073023,24561714) ∧
    roots 42 18 3 25 = (65217105,43887904) := by decide +kernel

end Fleet687.Rosser.Horner

#print axioms Fleet687.Rosser.Horner.cap_gate
#print axioms Fleet687.Rosser.Horner.cap_successor
#print axioms Fleet687.Rosser.Horner.small_original_models
