prelude
import FleetHelpers.TenHoleOrbit1
import FleetHelpers.TenHoleOrbit2
import FleetHelpers.TenHoleOrbit3
import FleetHelpers.TenHoleOrbit4
import Init.Data.List.Lemmas

namespace FleetHelpers.TenHoleSubsetBounds
open WordSampling TenHoleSubsetCertificate

def inside (u t : Nat) : Bool := (t &&& u) == t

private def concatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

def triples13 : List Nat :=
  concatMap (fun k => concatMap (fun j =>
    (List.range j).map fun i => 2^i + 2^j + 2^k) (List.range k)) (List.range 13)

def faces (holes : List Nat) (u : Nat) : List Nat :=
  triples13.filter fun t => !holes.contains t && inside u t

def card (u : Nat) : Nat :=
  ((List.range 13).filter fun j => (u &&& 2^j) != 0).length

def holesIn (holes : List Nat) (u : Nat) : Nat := (holes.filter (inside u)).length

def signed (holes : List Nat) (u : Nat) (value : Nat → Int) : Int :=
  total (faces holes u) value - (holesIn holes u : Int)

def ordinaryCap (k h : Nat) : Nat :=
  match k with
  | 0 | 1 | 2 => 0
  | 3 => if h = 0 then 1 else 0
  | 4 => 3
  | 5 => 7
  | 6 => 14
  | 7 => if h = 0 then 22 else 23
  | 8 => min 36 (34+h)
  | 9 => min 54 (48+2*h)
  | 10 => (([66,68,70,72,74,73,75] : List Nat)[min h 6]?).getD 0
  | 11 => (([89,92,94,96,98,100,100,101,101,102] : List Nat)[min h 9]?).getD 0
  | 12 => min (124+h) 136
  | _ => 161+h

def ceiling (holes : List Nat) (u : Nat) : Int :=
  (ordinaryCap (card u) (holesIn holes u) : Int) - (holesIn holes u : Int)

def complementScore (u : Nat) : Int :=
  let k : Int := card u
  let m : Int := card (u &&& 3)
  161-37*k+3*k*(k-1)+(k-2)*m-(if m=2 then 9 else 0)

/-- The subset ceilings and signed complement identity for the marked thirteen-point case. -/
structure SignedBounds (holes : List Nat) (value : Nat → Int) : Prop where
  box : ∀ t, 0 ≤ value t ∧ value t ≤ 1
  cap : ∀ u, u < 8192 → signed holes u value ≤ ceiling holes u
  complement : ∀ u, u < 8192 →
    signed holes u value + signed holes (8191-u) value = complementScore u

def rowBound (holes : List Nat) (r : Row) : Int :=
  if r.upper then (holesIn holes r.mask : Int) + ceiling holes r.mask
  else -((holesIn holes r.mask : Int) + complementScore r.mask - ceiling holes (8191-r.mask))

def checked (holes triples : List Nat) (r : Row) : Bool :=
  decide (r.mask < 8192 ∧ triples.filter (inside r.mask) = faces holes r.mask ∧
    r.bound = rowBound holes r)

theorem subsetSum (ts : List Nat) (r : Row) (v : Nat → Int) :
    total ts (fun t => entry r t * v t) =
      if r.upper then total (ts.filter (inside r.mask)) v
      else -(total (ts.filter (inside r.mask)) v) := by
  induction ts with
  | nil => cases r.upper <;> simp [total]
  | cons t ts ih =>
    change entry r t * v t + total ts (fun x => entry r x * v x) = _
    rw [ih]
    cases hu : r.upper <;> by_cases hm : t &&& r.mask = t <;>
      simp [List.filter_cons, total, inside, entry, hu, hm] <;> omega

theorem rowSound (holes triples : List Nat) (r : Row) (v : Nat → Int)
    (h : checked holes triples r = true) (s : SignedBounds holes v) :
    total triples (fun t => entry r t * v t) ≤ r.bound := by
  have ok : r.mask < 8192 ∧ triples.filter (inside r.mask) = faces holes r.mask ∧
      r.bound = rowBound holes r := of_decide_eq_true h
  have top := s.cap r.mask ok.1
  have bot := s.cap (8191-r.mask) (by omega)
  have eqn := s.complement r.mask ok.1
  unfold signed at top bot eqn
  rw [subsetSum, ok.2.1, ok.2.2]
  cases hx : r.upper <;> simp [rowBound, hx] <;> omega

theorem excludes (rows : List Row) (triples holes : List Nat)
    (allChecked : rows.all (checked holes triples) = true)
    (sep : separates rows triples) (v : Nat → Int) (h : SignedBounds holes v) : False := by
  apply TenHoleSubsetCertificate.impossible rows triples sep 1 (by decide) v
  · intro t _; exact h.box t
  · intro r hr
    have ok := List.all_eq_true.mp allChecked r hr
    simpa only [Int.one_mul] using rowSound holes triples r v ok h

end FleetHelpers.TenHoleSubsetBounds

namespace FleetHelpers.TenHoleOrbit1
open TenHoleSubsetBounds

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def holes : List Nat := [7, 388, 648, 3080, 784, 5136, 1184, 6176, 2368, 4672]

theorem checkedSubsets : rows.all (checked holes triples) = true := by decide

/-- The exact subset ceilings and pair-degree identity already contradict this marked configuration. -/
theorem excludedBySignedBounds (v : Nat → Int) (h : SignedBounds holes v) : False :=
  TenHoleSubsetBounds.excludes rows triples holes checkedSubsets strictCertificate v h

end FleetHelpers.TenHoleOrbit1

namespace FleetHelpers.TenHoleOrbit2
open TenHoleSubsetBounds

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def holes : List Nat := [7, 388, 648, 3080, 784, 5136, 1184, 6176, 2624, 4416]

theorem checkedSubsets : rows.all (checked holes triples) = true := by decide

/-- The exact subset ceilings and pair-degree identity already contradict this marked configuration. -/
theorem excludedBySignedBounds (v : Nat → Int) (h : SignedBounds holes v) : False :=
  TenHoleSubsetBounds.excludes rows triples holes checkedSubsets strictCertificate v h

end FleetHelpers.TenHoleOrbit2

namespace FleetHelpers.TenHoleOrbit3
open TenHoleSubsetBounds

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def holes : List Nat := [7, 388, 648, 3080, 1168, 4624, 2336, 5152, 2624, 4416]

theorem checkedSubsets : rows.all (checked holes triples) = true := by decide

/-- The exact subset ceilings and pair-degree identity already contradict this marked configuration. -/
theorem excludedBySignedBounds (v : Nat → Int) (h : SignedBounds holes v) : False :=
  TenHoleSubsetBounds.excludes rows triples holes checkedSubsets strictCertificate v h

end FleetHelpers.TenHoleOrbit3

namespace FleetHelpers.TenHoleOrbit4
open TenHoleSubsetBounds

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def holes : List Nat := [7, 388, 648, 3080, 1168, 6160, 1568, 4384, 2368, 4672]

theorem checkedSubsets : rows.all (checked holes triples) = true := by decide

/-- The exact subset ceilings and pair-degree identity already contradict this marked configuration. -/
theorem excludedBySignedBounds (v : Nat → Int) (h : SignedBounds holes v) : False :=
  TenHoleSubsetBounds.excludes rows triples holes checkedSubsets strictCertificate v h

end FleetHelpers.TenHoleOrbit4
