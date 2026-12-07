import Init

namespace FleetHelpers.ThreeMarkCube

def bit (v i : Nat) : Bool := v / 2 ^ i % 2 == 1

def rows (mask : Nat) : List Nat :=
  ((List.range 7).filter fun i => bit mask i).map fun i => i + 1

def distance (a b : Nat) : Nat :=
  ((List.range 3).filter fun j => bit a j != bit b j).length

def owner (rs : List Nat) (a j : Nat) : Bool :=
  !bit a j && rs.all fun b => (a == b || bit b j)

def sixGeometry : Bool :=
  (List.range 128).all fun mask =>
    let rs := rows mask
    rs.length != 6 || rs.all fun a =>
      rs.any (fun b => distance a b == 1) &&
      ((List.range 3).all fun j => !owner rs a j) &&
      (decide ((rs.filter fun b => distance a b == 3).length ≤ 1))

def fiveGeometry : Bool :=
  (List.range 128).all fun mask =>
    let rs := rows mask
    rs.length != 5 || rs.all fun a =>
      (decide ((rs.filter fun b => distance a b == 3).length ≤ 1)) &&
      ((List.range 3).all fun j =>
        !owner rs a j || rs.any fun b => distance a b == 1 && bit b j)

def independentBound : Bool :=
  (List.range 128).all fun mask =>
    let rs := rows mask
    !(rs.all fun a => rs.all fun b => distance a b != 1) || decide (rs.length ≤ 4)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem six_geometry : sixGeometry = true := by decide +kernel
theorem five_geometry : fiveGeometry = true := by decide +kernel
theorem independent_bound : independentBound = true := by decide +kernel

end FleetHelpers.ThreeMarkCube
