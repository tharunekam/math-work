import Std

/-! Exact finite table in the rank-7/9/10 coupled sieve. The proof checks
the homogeneous test, its periodicity and its count. The elliptic basis
and reduction-to-table computations are separate arithmetic certificates. -/
namespace CubeTriadClean

abbrev Pair := Nat × Nat
def homogeneous (x y z : Pair) : Bool :=
  decide ((x.1*y.1*z.1)%11 = (x.2*y.2*z.2)%11)

/-- Scaled cyclic ratios of a row necessarily satisfy the homogeneous test,
including when one or more factors vanish in the residue field. -/
theorem cycle_law (a b c k l m : Nat) :
    homogeneous (k*a,k*b) (l*b,l*c) (m*c,m*a) = true := by
  simp [homogeneous, Nat.mul_comm, Nat.mul_left_comm]

def a7 : Array Pair := #[(10,1),(1,2),(9,5),(10,4),(3,0),(8,6),(7,7),(6,8),(0,3),(4,10),(5,9),(2,1)]

def a9 : Array Pair := #[(10,1),(1,2),(9,5),(10,4),(3,0),(8,6),(7,7),(6,8),(0,3),(4,10),(5,9),(2,1)]

def a10 : Array Pair := #[(10,1),(3,4),(10,8),(2,5),(7,0),(1,6),(9,9),(6,1),(0,7),(5,2),(8,10),(4,3)]


def compatible (i j k : Nat) : Bool :=
  homogeneous (a7[i%12]!) (a9[j%12]!) (a10[k%12]!)

theorem periodic (i j k x y z : Nat) :
    compatible (i+x*12) (j+y*12) (k+z*12) = compatible i j k := by
  simp only [compatible, Nat.add_mul_mod_self_right]

theorem triple_identity_fails : compatible 0 0 0 = false := by decide

def countPass : Nat :=
  (List.range 12).foldl (fun n i => n + (List.range 12).foldl (fun s j =>
    s + ((List.range 12).filter (fun k => compatible i j k)).length) 0) 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem exact_label_count : countPass = 166 := by decide

#print axioms cycle_law
#print axioms periodic
#print axioms triple_identity_fails
#print axioms exact_label_count
end CubeTriadClean
