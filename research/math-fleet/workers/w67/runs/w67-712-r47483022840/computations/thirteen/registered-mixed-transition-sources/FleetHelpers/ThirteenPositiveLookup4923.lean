import FleetHelpers.PredecessorRosters13
import FleetHelpers.PositiveLinks
import FleetHelpers.NativeMapsN13E174L1G0000

namespace FleetHelpers.ThirteenPositiveLookup4923
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.PositiveLinks FleetHelpers.PredecessorRosters13

def links0 : List Nat := [59489012417427569507,59489012417428147043,59489012458230336359,59489017640108378987,59777232938777406311,59777233928767306595,59777234038288968551,59777234038289025895,59777241685477784419,59777241734869904231,59777241734870420327,59777247938950683499,59777247947540552555,59777247947540613995,59777248007669635947,59777248007670156139]
def indices0 : List Nat := [103,104,98,92,97,106,101,100,105,102,99,91,95,94,96,93]
theorem hit0 : ∀ a ∈ links0, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1418162463162069112140371237839531839668002731741412446693420211934 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target :=
  lookup_sound 1418162463162069112140371237839531839668002731741412446693420211934 PredecessorRosters13.native NativeMapsN13E174L1G0000.rows links0 indices0 (by decide +kernel)

def links : List Nat := links0
theorem supported : ∀ a ∈ links, ∃ r ∈ NativeMapsN13E174L1G0000.rows, r.base = 1418162463162069112140371237839531839668002731741412446693420211934 ∧ r.link = a ∧
    PredecessorRosters13.native[r.childId]? = some r.target := by
  intro a ha
  exact hit0 a ha

end FleetHelpers.ThirteenPositiveLookup4923
