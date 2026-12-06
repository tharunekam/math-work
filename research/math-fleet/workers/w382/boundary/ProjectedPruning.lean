import AvailabilityCatalogue
import ProjectedBound

namespace Erdos142Interval90.Boundary.ProjectedPruning
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema
open FourTermInterval.AvailabilityCatalogue

def pieces (k n : Nat) := [min k n,n-min k n]

theorem pieces_sum (k n : Nat) : (pieces k n).sum = n := by
  simp only [pieces,List.sum_cons,List.sum_nil,Nat.add_zero]
  have small := Nat.min_le_right k n
  omega

def charge (cap : Nat → Nat) (k j n m : Nat) :=
  budget cap (fun i => !(m.testBit i)) j (pieces k n)

def score (cap : Nat → Nat) (j n m : Nat) :=
  min (charge cap 0 j n m) (min (charge cap 6 j n m) (min (charge cap 11 j n m) (charge cap 16 j n m)))

theorem charge_valid {cs : List Nat} (known : CapsValid cs) (k : Nat) :
    ValidScore 45 (charge (bound cs) k) :=
  partition_valid known (pieces k) (fun n _ => pieces_sum k n)

theorem valid {cs : List Nat} (known : CapsValid cs) : ValidScore 45 (score (bound cs)) :=
  min_valid (charge_valid known 0)
    (min_valid (charge_valid known 6) (min_valid (charge_valid known 11) (charge_valid known 16)))

theorem projected {cs : List Nat} {a b : Nat} (known : CapsValid cs)
    (table : Nat → List (ForwardCapped.Rule 45))
    (checked : AvailabilityCatalogue.classify (score (bound cs)) (fun _ => false) table 45 0 0 (ProjectedBound.excluded a) 0 (b+1) = true) :
    ProjectedBound.Upper a b := by
  intro u free supported
  have strict := AvailabilityCatalogue.reject table (valid known) checked free (ProjectedBound.excluded_absent supported)
  omega

end Erdos142Interval90.Boundary.ProjectedPruning
