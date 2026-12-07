prelude
import FleetHelpers.TenHoleOrdinaryBounds
import FleetHelpers.TenHoleMatchingRoster

namespace FleetHelpers.TenHoleMatchingExclusion
open TenHoleSubsetBounds TenHoleIncidence TenHoleMatchingRoster

def modelRows (i : Nat) : List TenHoleIncidence.Row :=
  match i with
  | 0 => TenHoleOrbit1.incidenceRows
  | 1 => TenHoleOrbit2.incidenceRows
  | 2 => TenHoleOrbit3.incidenceRows
  | _ => TenHoleOrbit4.incidenceRows

/-- Pull a constraint mask back along a recorded permutation. -/
def pull (p u : Nat) : Nat :=
  (List.range 13).foldl (fun s i => if (u &&& 2^(digit p i)) != 0 then s+2^i else s) 0

def liftedRows (e : Nat) : List TenHoleIncidence.Row :=
  let code := e-8192
  (modelRows (code%4)).map fun r => { r with mask := pull (code/4) r.mask }

/-- Recheck the ordinary inequality certificate directly on the original labelled
triples, including every one of the 276 non-hole triple variables. -/
def extra (holes : List Nat) (e : Nat) : Bool :=
  if e < 8192 then true else
    let rows := liftedRows e
    rows.all admissible && decide (strict rows holes)

def replay : List (List Nat) → List Nat → Bool
  | [], [] => true
  | h::hs, e::es => extra h e && replay hs es
  | _, _ => false

theorem impossibleAt {holes : List Nat} {e : Nat}
    (w : explains holes e = true) (checked : extra holes e = true) (v : Nat → Int)
    (s : SignedBounds holes v) (o : OrdinaryBounds holes v) : False := by
  by_cases small : e < 8192
  · have gap : ceiling holes e + ceiling holes (8191-e) < complementScore e := by
      simpa [explains, small] using w
    have c₁ := s.cap e small
    have c₂ := s.cap (8191-e) (by omega)
    have eqn := s.complement e small
    omega
  · have valid : (liftedRows e).all admissible = true ∧ strict (liftedRows e) holes := by
      simpa [extra, small] using checked
    exact TenHoleIncidence.excludes (liftedRows e) holes valid.1 valid.2 v o

theorem impossibleMember {hs : List (List Nat)} {es : List Nat}
    (w : verified hs es = true) (r : replay hs es = true) :
    ∀ h, h ∈ hs → ∀ v, SignedBounds h v → OrdinaryBounds h v → False := by
  induction hs generalizing es with
  | nil => simp
  | cons x xs ih =>
    cases es with
    | nil => simp [verified] at w
    | cons e es =>
      have first : explains x e = true ∧ verified xs es = true := by simpa [verified] using w
      have second : extra x e = true ∧ replay xs es = true := by simpa [replay] using r
      intro h hh v s o
      cases hh with
      | head => exact impossibleAt first.1 second.1 v s o
      | tail _ mem => exact ih first.2 second.2 h mem v s o

end FleetHelpers.TenHoleMatchingExclusion

namespace FleetHelpers.TenHoleMatchingExclusion
open TenHoleMatchingRoster TenHoleSubsetBounds TenHoleIncidence

set_option maxRecDepth 64000
set_option maxHeartbeats 200000000

theorem checked00 : replay (candidates 0) (witnesses 0) = true := by decide
theorem checked01 : replay (candidates 1) (witnesses 1) = true := by decide
theorem checked02 : replay (candidates 2) (witnesses 2) = true := by decide
theorem checked03 : replay (candidates 3) (witnesses 3) = true := by decide
theorem checked04 : replay (candidates 4) (witnesses 4) = true := by decide
theorem checked05 : replay (candidates 5) (witnesses 5) = true := by decide
theorem checked06 : replay (candidates 6) (witnesses 6) = true := by decide
theorem checked07 : replay (candidates 7) (witnesses 7) = true := by decide
theorem checked08 : replay (candidates 8) (witnesses 8) = true := by decide
theorem checked09 : replay (candidates 9) (witnesses 9) = true := by decide
theorem checked10 : replay (candidates 10) (witnesses 10) = true := by decide
theorem checked11 : replay (candidates 11) (witnesses 11) = true := by decide
theorem checked12 : replay (candidates 12) (witnesses 12) = true := by decide
theorem checked13 : replay (candidates 13) (witnesses 13) = true := by decide
theorem checked14 : replay (candidates 14) (witnesses 14) = true := by decide
theorem checked15 : replay (candidates 15) (witnesses 15) = true := by decide
theorem checked16 : replay (candidates 16) (witnesses 16) = true := by decide
theorem checked17 : replay (candidates 17) (witnesses 17) = true := by decide
theorem checked18 : replay (candidates 18) (witnesses 18) = true := by decide
theorem checked19 : replay (candidates 19) (witnesses 19) = true := by decide
theorem checked20 : replay (candidates 20) (witnesses 20) = true := by decide
theorem checked21 : replay (candidates 21) (witnesses 21) = true := by decide
theorem checked22 : replay (candidates 22) (witnesses 22) = true := by decide
theorem checked23 : replay (candidates 23) (witnesses 23) = true := by decide
theorem checked24 : replay (candidates 24) (witnesses 24) = true := by decide
theorem checked25 : replay (candidates 25) (witnesses 25) = true := by decide
theorem checked26 : replay (candidates 26) (witnesses 26) = true := by decide
theorem checked27 : replay (candidates 27) (witnesses 27) = true := by decide
theorem checked28 : replay (candidates 28) (witnesses 28) = true := by decide
theorem checked29 : replay (candidates 29) (witnesses 29) = true := by decide
theorem checked30 : replay (candidates 30) (witnesses 30) = true := by decide
theorem checked31 : replay (candidates 31) (witnesses 31) = true := by decide
theorem checked32 : replay (candidates 32) (witnesses 32) = true := by decide
theorem checked33 : replay (candidates 33) (witnesses 33) = true := by decide
theorem checked34 : replay (candidates 34) (witnesses 34) = true := by decide
theorem checked35 : replay (candidates 35) (witnesses 35) = true := by decide
theorem checked36 : replay (candidates 36) (witnesses 36) = true := by decide
theorem checked37 : replay (candidates 37) (witnesses 37) = true := by decide
theorem checked38 : replay (candidates 38) (witnesses 38) = true := by decide
theorem checked39 : replay (candidates 39) (witnesses 39) = true := by decide
theorem checked40 : replay (candidates 40) (witnesses 40) = true := by decide
theorem checked41 : replay (candidates 41) (witnesses 41) = true := by decide
theorem checked42 : replay (candidates 42) (witnesses 42) = true := by decide
theorem checked43 : replay (candidates 43) (witnesses 43) = true := by decide
theorem checked44 : replay (candidates 44) (witnesses 44) = true := by decide

theorem checkedBucket (n : Nat) (hn : n < 45) : replay (candidates n) (witnesses n) = true := by
  match n with
  | 0 => exact checked00
  | 1 => exact checked01
  | 2 => exact checked02
  | 3 => exact checked03
  | 4 => exact checked04
  | 5 => exact checked05
  | 6 => exact checked06
  | 7 => exact checked07
  | 8 => exact checked08
  | 9 => exact checked09
  | 10 => exact checked10
  | 11 => exact checked11
  | 12 => exact checked12
  | 13 => exact checked13
  | 14 => exact checked14
  | 15 => exact checked15
  | 16 => exact checked16
  | 17 => exact checked17
  | 18 => exact checked18
  | 19 => exact checked19
  | 20 => exact checked20
  | 21 => exact checked21
  | 22 => exact checked22
  | 23 => exact checked23
  | 24 => exact checked24
  | 25 => exact checked25
  | 26 => exact checked26
  | 27 => exact checked27
  | 28 => exact checked28
  | 29 => exact checked29
  | 30 => exact checked30
  | 31 => exact checked31
  | 32 => exact checked32
  | 33 => exact checked33
  | 34 => exact checked34
  | 35 => exact checked35
  | 36 => exact checked36
  | 37 => exact checked37
  | 38 => exact checked38
  | 39 => exact checked39
  | 40 => exact checked40
  | 41 => exact checked41
  | 42 => exact checked42
  | 43 => exact checked43
  | 44 => exact checked44
  | _+45 => omega

/-- All labelled hole sets generated by the certified degree profile are excluded.
Both the hereditary signed counts and the ordinary incidence conditions are
evaluated on the original labels of the supplied hole set. -/
theorem excludesEveryMatching (a : Nat) (ha : a < 45)
    (holes : List Nat) (member : holes ∈ candidates a) (v : Nat → Int)
    (s : SignedBounds holes v) (o : OrdinaryBounds holes v) : False :=
  impossibleMember (verifiedBucket a ha) (checkedBucket a ha) holes member v s o

end FleetHelpers.TenHoleMatchingExclusion
