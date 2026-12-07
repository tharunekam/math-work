prelude
import FleetHelpers.SquareCoverage
import FleetHelpers.SquareChart00
import FleetHelpers.SquareChart01
import FleetHelpers.SquareChart02
import FleetHelpers.SquareChart03
import FleetHelpers.SquareChart04
import FleetHelpers.SquareChart05
import FleetHelpers.SquareChart06
import FleetHelpers.SquareChart07
import FleetHelpers.SquareChart08
import FleetHelpers.SquareChart09
import FleetHelpers.SquareChart10
import FleetHelpers.SquareChart11
import FleetHelpers.SquareChart12
import FleetHelpers.SquareChart13
import FleetHelpers.SquareChart14
import FleetHelpers.SquareChart15
import FleetHelpers.SquareChart16
import FleetHelpers.SquareChart17
import FleetHelpers.SquareChart18
import FleetHelpers.SquareChart19
import FleetHelpers.SquareChart20
import FleetHelpers.SquareChart21
import FleetHelpers.SquareChart22
import FleetHelpers.SquareChart23
import FleetHelpers.SquareChart24
import FleetHelpers.SquareChart25
import FleetHelpers.SquareChart26
import FleetHelpers.SquareChart27
import FleetHelpers.SquareChart28
import FleetHelpers.SquareChart29
import FleetHelpers.SquareChart30
import FleetHelpers.SquareChart31
import FleetHelpers.SquareChart32
import FleetHelpers.SquareChart33
import FleetHelpers.SquareChart34
import FleetHelpers.SquareChart35

namespace FleetHelpers.SquarePolar
set_option maxHeartbeats 6000000

theorem bounded (t a b c d : Int) (ta : 0≤a) (tb : 0≤b) (tc : 0≤c) (td : 0≤d) (ua : a≤t) (ub : b≤t) (uc : c≤t) (ud : d≤t) :
    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ :=
  cover cell00 cell01 cell02 cell03 cell04 cell05 cell06 cell07 cell08 cell09 cell10 cell11 cell12 cell13 cell14 cell15 cell16 cell17 cell18 cell19 cell20 cell21 cell22 cell23 cell24 cell25 cell26 cell27 cell28 cell29 cell30 cell31 cell32 cell33 cell34 cell35 t a b c d ta tb tc td ua ub uc ud

#print axioms bounded
end FleetHelpers.SquarePolar
