import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4934
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [24652624537074618285,26884086675624644461,26957904596335005501,26958326808800087484,26958326808800087853,33605085773389581756,33605226510877789629,33605226510877805997,33605226510877806012,33605226510877920573,33605226510877920700,33747159159816146413,33819076016365849965,33819076016365850044,33819146385110011261,59777252453496081261]
def indices0 : List Nat := [168,169,170,178,171,174,173,179,176,182,175,172,181,177,180,183]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1417379885008052573325238821196444335609342160415564175251593862878 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1417379885008052573325238821196444335609342160415564175251593862878 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1417379885008052573325238821196444335609342160415564175251593862878 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4934
