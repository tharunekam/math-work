import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4924
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [24537847609273726956,24683582386533611452,24684145336486809517,24684145336487032252,24684145336487032748,33636747310289696188,33636747310289980861,33636747310289997229,33636747310289997244,33778609590483924476,33778679959228102076,33778679959228102124,33778679959228337645,34861724192731477436]
def indices0 : List Nat := [107,108,109,119,110,116,114,120,117,111,118,113,112,115]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1418162463162069112140371276631700737208276598051463552388523925214 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1418162463162069112140371276631700737208276598051463552388523925214 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1418162463162069112140371276631700737208276598051463552388523925214 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4924
