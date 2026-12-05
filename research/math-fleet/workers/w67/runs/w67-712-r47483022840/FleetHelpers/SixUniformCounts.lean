import FleetHelpers.SixUniformCount00
import FleetHelpers.SixUniformCount01
import FleetHelpers.SixUniformCount02
import FleetHelpers.SixUniformCount03
import FleetHelpers.SixUniformCount04
import FleetHelpers.SixUniformCount05
import FleetHelpers.SixUniformCount06
import FleetHelpers.SixUniformCount07
import FleetHelpers.SixUniformCount08
import FleetHelpers.SixUniformCount09
import FleetHelpers.SixUniformCount10
import FleetHelpers.SixUniformCount11
import FleetHelpers.SixUniformCount12
import FleetHelpers.SixUniformCount13
import FleetHelpers.SixUniformCount14
import FleetHelpers.SixUniformCount15
namespace FleetHelpers.SixUniformSize
open FleetHelpers.SixColorMasks

private theorem all_pages (n : Nat) (bound : n<16) : checked n=true := by
  match n with
  | 0 => exact count0
  | 1 => exact count1
  | 2 => exact count2
  | 3 => exact count3
  | 4 => exact count4
  | 5 => exact count5
  | 6 => exact count6
  | 7 => exact count7
  | 8 => exact count8
  | 9 => exact count9
  | 10 => exact count10
  | 11 => exact count11
  | 12 => exact count12
  | 13 => exact count13
  | 14 => exact count14
  | 15 => exact count15
  | k+16 => omega

theorem size (m : Nat) (hm : m<4096) (reg : balanced m=true) : orderedEdges m=120 := by
  have chk := all_pages (m/256) (by omega)
  have h := List.all_eq_true.mp chk (m%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change (!balanced (m/256*256+m%256) || orderedEdges (m/256*256+m%256) == 120)=true at h
  rw [show m/256*256+m%256=m by omega,reg] at h
  simpa using h

#print axioms size
end FleetHelpers.SixUniformSize
