prelude
import RamseyPairCylinder
namespace Erdos77CliqueIndependence
open Erdos77Binary (Cube total)
open Erdos77BinarySwitch (sum_add)
open Erdos77ExtensionRows (Table Mask size Monochrome)
open Erdos77Face (fixedCell)
open Erdos77CycleGap (bit)

def monoHit (n : Nat) (s : Mask) (x : Cube n) : Int :=
  bit (fixedCell n s true x)+bit (fixedCell n s false x)

/-- Clearing denominators in the fair-vertex-coloring probability
shows that monochromaticity of a red clique and a blue clique is
independent, even when their common vertex is present. -/
theorem fair_pair_independent (n : Nat) (G : Table) (s t : Mask)
    (red : Monochrome n G true s) (blue : Monochrome n G false t) :
    (2:Int)^(size n s+size n t)*total n (fun x => monoHit n s x*monoHit n t x)=4*(2:Int)^n := by
  have intersection:=opposite_intersection n G s t red blue
  have dim:=sizes n s t
  have form:=oriented_joint_count n s t
  unfold monoHit
  simp only [Int.add_mul,Int.mul_add,sum_add,form]
  by_cases share:meetSize n s t=0
  · have equ : size n s+size n t+freeSize n s t=n := by omega
    simp only [share,or_true,if_true]
    have factor (v : Int) : v+v+(v+v)=4*v := by omega
    rw [factor]
    rw [←Int.pow_add,equ]
  · have one : meetSize n s t=1 := by omega
    have equ : size n s+size n t+freeSize n s t=n+1 := by omega
    simp [share]
    have factor (v : Int) : v+v=2*v := by omega
    rw [factor,←Int.pow_add,equ,Int.pow_succ]
    omega

end Erdos77CliqueIndependence

#print axioms Erdos77CliqueIndependence.fair_pair_independent
