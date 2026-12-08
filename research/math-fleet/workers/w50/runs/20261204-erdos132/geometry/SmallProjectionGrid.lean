import Std

namespace Erdos132.ProjectionGrid

def marked (mask i : Nat) : Bool := (mask / 2^i) % 2 == 1

def countSites (mask : Nat) : Nat := ((List.range 4).filter (marked mask)).length

def cornerSpokes (corners axes : Nat) : Nat :=
  (List.range 4).foldl (fun total i =>
    if marked corners i then
      total + (if marked axes i then 1 else 0) +
        (if marked axes ((i+1)%4) then 1 else 0)
    else total) 0

/-- Two axial sites may not have one of the four present corners as midpoint. -/
def noMarkedMidpoint (corners axes : Nat) : Bool :=
  (List.range 4).all (fun i =>
    !(marked corners i && marked axes i && marked axes ((i+1)%4)))

/-- In sizes five to seven the only frequent diagrams without a marked midpoint
have all four corners and a pair of opposite axial sites. -/
theorem only_opposite_axes (corners axes : Fin 16) (hm : noMarkedMidpoint corners.val axes.val=true)
    (lo : 5≤1+countSites corners.val+countSites axes.val)
    (hi : 1+countSites corners.val+countSites axes.val≤7)
    (frequent : 1+countSites corners.val+countSites axes.val <
      countSites corners.val+cornerSpokes corners.val axes.val) :
    corners.val=15 ∧ (axes.val=5 ∨ axes.val=10) := by
  revert frequent hi lo hm axes corners
  decide +kernel

end Erdos132.ProjectionGrid

#print axioms Erdos132.ProjectionGrid.only_opposite_axes
