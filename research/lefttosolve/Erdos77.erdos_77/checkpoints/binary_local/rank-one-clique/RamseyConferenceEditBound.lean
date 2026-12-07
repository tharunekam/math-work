prelude
import RamseySignedQuadratic
import RamseySignedPairs
import RamseyRankOneClique

namespace Erdos77ConferenceEdits

open Erdos77SignedPairs Erdos77TripleEnergy Erdos77SignedApproximation
open Erdos77GreedyIndependence (edges)
open Lean.Grind Erdos77FactorRigidity Erdos77GaussianPivots

def seidel (G : Nat → Nat → Bool) (i j : Nat) : Int :=
  if i=j then 0 else if G i j then 1 else -1

def bordered (n : Nat) (G : Nat → Nat → Bool) (i j : Nat) : Int :=
  if i=n then (if j=n then 0 else 1) else if j=n then 1 else seidel G i j

def spin (C : Nat → Bool) (i : Nat) : Int := if C i then 1 else -1
def wrong (G : Nat → Nat → Bool) (C : Nat → Bool) (i j : Nat) : Bool := (C i && C j) != G i j
def gain (G : Nat → Nat → Bool) (C : Nat → Bool) (i j : Nat) : Int :=
  if i=j then 0 else flag (G i j)-flag (wrong G C i j)

private theorem sign_sym {G : Nat → Nat → Bool} (sym : ∀ i j,G i j=G j i) (i j : Nat) :
    seidel G i j=seidel G j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [seidel,if_neg h,if_neg (Ne.symm h),sym i j]

private theorem gain_sym {G : Nat → Nat → Bool} (sym : ∀ i j,G i j=G j i) (C : Nat → Bool) (i j : Nat) :
    gain G C i j=gain G C j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp only [gain,if_neg h,if_neg (Ne.symm h),wrong,sym i j,Bool.and_comm (C i) (C j)]

private theorem signed_gain (G : Nat → Nat → Bool) (C : Nat → Bool) (i j : Nat) :
    (spin C i*(seidel G i j*spin C j)+spin C i*seidel G i j)+(1+spin C j)*seidel G i j=4*gain G C i j := by
  by_cases h : i=j
  · subst j; simp [seidel,gain]
  · cases ci : C i <;> cases cj : C j <;> cases r : G i j <;>
      simp [spin,seidel,gain,flag,wrong,h,ci,cj,r]

/-- Exact identity between the signed energy and the edge improvement of a
clique approximation on any balanced regular graph. -/
theorem spin_gain (n : Nat) (G : Nat → Nat → Bool) (sym : ∀ i j,G i j=G j i)
    (row : ∀ i, i<n → total n (seidel G i)=0) (C : Nat → Bool) :
    total n (fun i => spin C i * correlation n (seidel G) (spin C) i) =
      8*((edges G (vertices n):Int)-(edges (wrong G C) (vertices n):Int)) := by
  let f := fun i j => spin C i*(seidel G i j*spin C j)
  let a := fun i j => spin C i*seidel G i j
  let b := fun i j => (1+spin C j)*seidel G i j
  have za : squareSum n a=0 := square_const_rows (seidel G) (spin C) row
  have zb : squareSum n b=0 := by
    calc
      _ = squareSum n (fun i j => (1+spin C i)*seidel G j i) := total_comm n n b
      _ = squareSum n (fun i j => (1+spin C i)*seidel G i j) := by
        apply square_congr
        intro i _ j _
        rw [sign_sym sym j i]
      _ = 0 := square_const_rows (seidel G) _ row
  have point : squareSum n (fun i j => (f i j+a i j)+b i j)=
      squareSum n (fun i j => 4*gain G C i j) := square_congr (fun i _ j _ => signed_gain G C i j)
  rw [square_add,square_add,za,zb,Int.add_zero,Int.add_zero,square_scale,
    square_eq_twice_triangle n (gain G C) (gain_sym sym C) (fun i => by simp [gain])] at point
  have expand : total n (fun i => spin C i*correlation n (seidel G) (spin C) i)=squareSum n f := by
    apply total_congr
    intro i _
    exact (total_scale n (spin C i) (fun j => seidel G i j*spin C j)).symm
  have lower : triangle n (gain G C)=triangle n (fun i j => flag (G i j)-flag (wrong G C i j)) :=
    triangle_congr (fun i _ j hj => if_neg (by omega))
  rw [lower,triangle_sub,triangle_edges,triangle_edges] at point
  rw [expand,point]
  omega

/-- A bordered conference Gram certificate controls all sign vectors without
introducing real square roots. The integer test parameter is arbitrary. -/
theorem conference_spin (n : Nat) (t : Int) (G : Nat → Nat → Bool)
    (gram : ∀ x,x<n+1 → ∀ y,y<n+1 → total (n+1) (fun j => bordered n G j x*bordered n G j y)=
      if x=y then (n:Int) else 0) (z : Nat → Int) (zs : ∀ i, i<n → z i=1 ∨ z i= -1) :
    (2*t)*total n (fun i => z i*correlation n (seidel G) z i) ≤ ((n:Int)+t*t)*n := by
  let v := fun i => if i<n then z i else 0
  have vz (i : Nat) (hi : i<n) : v i=z i := if_pos hi
  have edge : v n=0 := if_neg (Nat.lt_irrefl _)
  have unit : total (n+1) (fun i => v i*v i)=n := by
    change total n (fun i => v i*v i)+v n*v n=n
    rw [edge,Int.zero_mul,Int.add_zero]
    calc
      _ = total n (fun _ => (1:Int)) := by
        apply total_congr
        intro i hi
        rw [vz i hi]
        rcases zs i hi with h|h <;> rw [h] <;> decide
      _ = n := by rw [total_constant,Int.mul_one]
  have same (i : Nat) (hi : i<n) : correlation (n+1) (bordered n G) v i=correlation n (seidel G) z i := by
    change total n (fun j => bordered n G i j*v j)+bordered n G i n*v n=_
    rw [edge,Int.mul_zero,Int.add_zero]
    apply total_congr
    intro j hj
    simp only [bordered,if_neg (by omega : i≠n),if_neg (by omega : j≠n),vz j hj]
  have form : total (n+1) (fun i => v i*correlation (n+1) (bordered n G) v i)=
      total n (fun i => z i*correlation n (seidel G) z i) := by
    change total n _+v n*correlation (n+1) (bordered n G) v n=_
    rw [edge,Int.zero_mul,Int.add_zero]
    apply total_congr
    intro i hi
    rw [vz i hi,same i hi]
  have h := signed_quadratic_bound (n+1) n t (bordered n G) v gram
  rw [form,unit] at h
  exact h

private theorem clique_count {K : Type} [Field K] (n : Nat) (G : Nat → Nat → Bool)
    (sym : ∀ i j,G i j=G j i) (C : Nat → Bool) :
    errorCount G (cliqueMatrix (K:=K) C) (vertices n)=edges (wrong G C) (vertices n) := by
  unfold errorCount
  apply Int.ofNat_inj.mp
  rw [← triangle_edges,← triangle_edges]
  apply triangle_congr
  intro x _ y hy
  have ne : x≠y := by omega
  congr 1
  unfold marked
  rw [sym y x]
  cases a : C x <;> cases b : C y <;> cases c : G x y <;>
    simp [cliqueMatrix,wrong,a,b,c,ne,Field.zero_ne_one,Ne.symm Field.zero_ne_one]

/-- Every width-one approximation over any field of a regular conference
graph obeys a signed-square edit bound at every nonnegative integer parameter. -/
theorem conference_rank_one_bound {K : Type} [Field K] (n : Nat) (G : Nat → Nat → Bool)
    (sym : ∀ i j,G i j=G j i) (row : ∀ i, i<n → total n (seidel G i)=0)
    (gram : ∀ x,x<n+1 → ∀ y,y<n+1 → total (n+1) (fun j => bordered n G j x*bordered n G j y)=
      if x=y then (n:Int) else 0) (t : Int) (ht : 0≤t)
    (M : Nat → Nat → K) (hm : FactorRankAtMost 1 M) :
    16*t*((edges G (vertices n):Int)-(errorCount G M (vertices n):Int)) ≤ ((n:Int)+t*t)*n := by
  obtain ⟨C,mono⟩ := rank_one_clique_replacement G sym M hm
  have le := mono (vertices n)
  rw [clique_count n G sym C] at le
  have h := conference_spin n t G gram (spin C) (fun i _ => by cases c : C i <;> simp [spin,c])
  rw [spin_gain n G sym row C] at h
  have A : (2*t)*8=16*t := by grind
  rw [← Int.mul_assoc,A] at h
  have diff : (edges G (vertices n):Int)-(errorCount G M (vertices n):Int) ≤
      (edges G (vertices n):Int)-(edges (wrong G C) (vertices n):Int) := by omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left diff (by omega)) h

end Erdos77ConferenceEdits

#print axioms Erdos77ConferenceEdits.spin_gain
#print axioms Erdos77ConferenceEdits.conference_spin
#print axioms Erdos77ConferenceEdits.conference_rank_one_bound
