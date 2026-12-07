prelude
import RamseyPaleySignedTable
import RamseySignedPairs

namespace Erdos77PaleyRankOne

open Erdos77SignedPairs Erdos77TripleEnergy
open Erdos77GreedyIndependence (edges)

def spin (C : Nat → Bool) (i : Nat) : Int := if C i then 1 else -1
def wrongClique (C : Nat → Bool) (i j : Nat) : Bool := (C i && C j) != graph i j
def gain (C : Nat → Bool) (i j : Nat) : Int :=
  if i=j then 0 else flag (graph i j)-flag (wrongClique C i j)

private theorem gain_sym (C : Nat → Bool) (i j : Nat) : gain C i j=gain C j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [gain,if_neg h,if_neg (Ne.symm h),wrongClique,graph_sym i j,Bool.and_comm (C i) (C j)]

private theorem signed_gain (C : Nat → Bool) (i j : Nat) :
    (spin C i*(sign i j*spin C j)+spin C i*sign i j)+(1+spin C j)*sign i j=4*gain C i j := by
  by_cases h : i=j
  · subst j; simp [sign,gain]
  · cases ci : C i <;> cases cj : C j <;> cases r : graph i j <;>
      simp [spin,sign,gain,flag,wrongClique,h,ci,cj,r]

/-- The signed quadratic form is eight times the number of corrected edges
minus the number of new edge errors in a clique-with-isolates approximation. -/
theorem spin_eq_eight_gain (C : Nat → Bool) :
    total 17 (fun i => spin C i * correlation 17 sign (spin C) i) =
      8*((edges graph (vertices 17):Int)-(edges (wrongClique C) (vertices 17):Int)) := by
  let f := fun i j => spin C i*(sign i j*spin C j)
  let a := fun i j => spin C i*sign i j
  let b := fun i j => (1+spin C j)*sign i j
  have row (i : Nat) (hi : i<17) : total 17 (sign i)=0 := sign_rows_zero ⟨i,hi⟩
  have za : squareSum 17 a=0 := square_const_rows sign (spin C) row
  have zb : squareSum 17 b=0 := by
    calc
      _ = squareSum 17 (fun i j => (1+spin C i)*sign j i) := total_comm 17 17 b
      _ = squareSum 17 (fun i j => (1+spin C i)*sign i j) := by
        apply square_congr
        intro i _ j _
        rw [sign_sym j i]
      _ = 0 := square_const_rows sign _ row
  have point : squareSum 17 (fun i j => (f i j+a i j)+b i j)=
      squareSum 17 (fun i j => 4*gain C i j) := square_congr (fun i _ j _ => signed_gain C i j)
  rw [square_add,square_add,za,zb,Int.add_zero,Int.add_zero,square_scale,
    square_eq_twice_triangle 17 (gain C) (gain_sym C) (fun i => by simp [gain])] at point
  have expand : total 17 (fun i => spin C i*correlation 17 sign (spin C) i)=squareSum 17 f := by
    apply total_congr
    intro i _
    exact (total_scale 17 (spin C i) (fun j => sign i j*spin C j)).symm
  have lower : triangle 17 (gain C)=triangle 17 (fun i j => flag (graph i j)-flag (wrongClique C i j)) :=
    triangle_congr (fun i _ j hj => if_neg (by omega))
  rw [lower,triangle_sub,triangle_edges,triangle_edges] at point
  rw [expand,point]
  omega

theorem paley_edges : edges graph (vertices 17)=68 := by decide +kernel

/-- Every one-clique subset model disagrees with at least sixty of the
one hundred and thirty-six unordered pairs of the Paley graph of order seventeen. -/
theorem clique_errors_lower (C : Nat → Bool) : 60 ≤ edges (wrongClique C) (vertices 17) := by
  have h := paley_spin_bound (spin C) (fun i _ => by cases c : C i <;> simp [spin,c])
  rw [spin_eq_eight_gain,paley_edges] at h
  omega

def witness (i : Nat) : Bool := [0,1,2,4,6,8,9,10].contains (i%17)
theorem witness_sixty : edges (wrongClique witness) (vertices 17)=60 := by decide +kernel

end Erdos77PaleyRankOne

#print axioms Erdos77PaleyRankOne.spin_eq_eight_gain
#print axioms Erdos77PaleyRankOne.paley_edges
#print axioms Erdos77PaleyRankOne.clique_errors_lower
#print axioms Erdos77PaleyRankOne.witness_sixty
