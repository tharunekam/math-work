import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4940
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [52265798060385979755,52265810333255028071,52265810429890690403,52265810429891792227,52295048643079765315,52842252393860787559,52842253452570164579,52842253493372349799,52842253493372407143,52842258666660519275,52842258675250388331,52842258675250449771,52842258804098424171,52842258804099468651,52842269986045783399,52842269986046823783]
def indices0 : List Nat := [195,198,210,201,209,193,202,203,200,194,204,197,208,196,207,199]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1412943398697400304516973996893684329747361584100807419303809424862 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1412943398697400304516973996893684329747361584100807419303809424862 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links1 : List Nat := [52842270074092617059,61642023378965396579]
def indices1 : List Nat := [206,205]
theorem hit1 : ∀ a ∈ links1, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1412943398697400304516973996893684329747361584100807419303809424862 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1412943398697400304516973996893684329747361584100807419303809424862 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links1 indices1 (by decide +kernel)

def links : List Nat := (links0 ++ links1)
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1412943398697400304516973996893684329747361584100807419303809424862 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  rcases List.mem_append.mp ha with part | ha
  · exact hit0 a part
  exact hit1 a ha

end FleetHelpers.ThirteenPositiveLookup4940
