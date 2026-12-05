prelude
import RamseyWelchCells

namespace Erdos77WelchExterior

open Erdos77TripleEnergy (total total_add total_scale total_constant total_congr total_single)
open Erdos77InducedBias (sum_mono)
open Erdos77Welch (dot)
open Erdos77WelchCells (cell phase oversized_cell)

private def pairBit (p q a b : Bool) : Int := if p=a ∧ q=b then 1 else 0
def pairCell (n : Nat) (a b : Nat → Bool) (p q : Bool) : Int :=
  total n (fun x => pairBit p q (a x) (b x))

theorem pair_bounds_of_cells (n : Nat) (a b : Nat → Bool) (D : Int)
    (cap : ∀p q, 4*pairCell n a b p q≤(n:Int)+D) :
    let h:=dot n (fun x => phase (a x)) (fun x => phase (b x))
    (-D≤h ∧ h≤D) := by
  let h (x : Nat) := phase (a x)*phase (b x)
  let f (p q : Bool) (x : Nat) := pairBit p q (a x) (b x)
  have plus (x : Nat) (_ : x<n) : 1+h x=2*(f false false x+f true true x) := by
    unfold h f; cases a x <;> cases b x <;> rfl
  have minus (x : Nat) (_ : x<n) : 1=h x+2*(f false true x+f true false x) := by
    unfold h f; cases a x <;> cases b x <;> rfl
  have x:=total_congr plus
  have y:=total_congr minus
  rw [total_add,total_constant,Int.mul_one,total_scale,total_add] at x
  rw [total_constant,Int.mul_one,total_add,total_scale,total_add] at y
  have p:=cap false false
  have q:=cap true true
  have r:=cap false true
  have s:=cap true false
  change 4*total n (f false false)≤_ at p
  change 4*total n (f true true)≤_ at q
  change 4*total n (f false true)≤_ at r
  change 4*total n (f true false)≤_ at s
  change -D≤total n h ∧ total n h≤D
  omega

def outside : List Nat → (Nat → Int) → Nat → Int
  | [], f, x => f x
  | z::zs, f, x => if z=x then 0 else outside zs f x

private theorem outside_le (zs : List Nat) (f : Nat → Int) (h : ∀x, f x≤1) (x : Nat) :
    outside zs f x≤1 := by
  induction zs with
  | nil => exact h x
  | cons z zs ih => unfold outside; split; decide; exact ih

/-- Excluding t specified columns loses at most t for all indicator sums, even
when the pins repeat or lie outside the summation interval. -/
theorem deletion_loss (n : Nat) (zs : List Nat) (f : Nat → Int) (h : ∀x, f x≤1) :
    total n f≤total n (outside zs f)+(zs.length:Int) := by
  induction zs with
  | nil => simp [outside]
  | cons z zs ih =>
    have p (x : Nat) (_ : x<n) :
        outside zs f x≤outside (z::zs) f x+(if z=x then 1 else 0) := by
      by_cases eq : z=x
      · rw [outside,if_pos eq,if_pos eq]
        exact outside_le zs f h x
      · rw [outside,if_neg eq,if_neg eq,Int.add_zero]
        exact Int.le_refl _
    have t:=sum_mono p
    rw [total_add,total_single] at t
    have lim : (if z<n then (1:Int) else 0)≤1 := by split <;> decide
    simp only [List.length_cons,Int.natCast_succ]
    omega

def exteriorPair (n : Nat) (a : Nat → Nat → Bool) (i j : Nat) (p q : Bool) : Int :=
  total n (outside [i,j] (fun x => pairBit p q (a i x) (a j x)))

private def fourBit (p q r s a b c d : Bool) : Int :=
  if p=a ∧ q=b ∧ r=c ∧ s=d then 1 else 0

def exteriorFour (n : Nat) (a : Nat → Nat → Bool) (i j k l : Nat) (p q r s : Bool) : Int :=
  total n (outside [i,j,k,l] (fun x => fourBit p q r s (a i x) (a j x) (a k x) (a l x)))

private theorem pair_deletion (n : Nat) (a : Nat → Nat → Bool) (i j : Nat) (p q : Bool) :
    pairCell n (a i) (a j) p q≤exteriorPair n a i j p q+2 := by
  exact deletion_loss n [i,j] _ (fun _ => by unfold pairBit; split <;> decide)

private theorem four_deletion (n : Nat) (a : Nat → Nat → Bool) (i j k l : Nat) (p q r s : Bool) :
    cell n (a i) (a j) (a k) (a l) p q r s≤exteriorFour n a i j k l p q r s+4 := by
  change total n (fun x => fourBit p q r s (a i x) (a j x) (a k x) (a l x))≤_
  exact deletion_loss n [i,j,k,l] _ (fun _ => by unfold fourBit; split <;> decide)

private theorem sq_le {h D : Int} (lo : -D≤h) (hi : h≤D) (d0 : 0≤D) : h*h≤D*D := by
  have mono (t : Int) (t0 : 0≤t) (tD : t≤D) : t*t≤D*D :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right tD t0) (Int.mul_le_mul_of_nonneg_left tD d0)
  by_cases h0 : 0≤h
  · exact mono h h0 hi
  · simpa only [Int.neg_mul_neg] using mono (-h) (by omega) (by omega)

/-- For every binary square table, outside all pinned rows, either a mixed pair
exceeds its quarter-order cap or a mixed four-tuple through the two anchors
exceeds its sixteenth-order cap. The theorem includes loopless two-colorings. -/
theorem pair_or_four {n : Nat} (hn : 9≤n) (a : Nat → Nat → Bool) (L : Int)
    (l0 : 0≤L) (large : 4*((L+64)*(L+64))≤(n:Int)) :
    (∃i, i<n ∧ ∃j, j<n ∧ i≠j ∧ ∃p q, (n:Int)+L<4*exteriorPair n a i j p q) ∨
    (∃u, u<n-2 ∧ ∃v, v<n-2 ∧ u≠v ∧ ∃p q r s,
      (n:Int)+L<16*exteriorFour n a 0 (u+2) 1 (v+2) p q r s) := by
  by_cases bad : ∃i, i<n ∧ ∃j, j<n ∧ i≠j ∧ ∃p q, (n:Int)+L<4*exteriorPair n a i j p q
  · exact Or.inl bad
  apply Or.inr
  let D:=L+64
  have d0 : 0≤D := by dsimp [D]; omega
  have pairRaw (i : Nat) (hi : i<n) (j : Nat) (hj : j<n) (ne : i≠j) (p q : Bool) :
      4*pairCell n (a i) (a j) p q≤(n:Int)+D := by
    have cut : 4*exteriorPair n a i j p q≤(n:Int)+L := by
      by_cases t : (n:Int)+L<4*exteriorPair n a i j p q
      · exact (bad ⟨i,hi,j,hj,ne,p,q,t⟩).elim
      · omega
    have h:=pair_deletion n a i j p q
    dsimp only [D]
    omega
  have pair := fun i hi j hj ne =>
    sq_le (pair_bounds_of_cells n (a i) (a j) D (pairRaw i hi j hj ne)).1
      (pair_bounds_of_cells n (a i) (a j) D (pairRaw i hi j hj ne)).2 d0
  obtain ⟨u,hu,v,hv,ne,p,q,r,s,over⟩:=oversized_cell hn a D d0 large pair
  refine ⟨u,hu,v,hv,ne,p,q,r,s,?_⟩
  have h:=four_deletion n a 0 (u+2) 1 (v+2) p q r s
  dsimp only [D] at over
  omega

end Erdos77WelchExterior

#print axioms Erdos77WelchExterior.pair_bounds_of_cells
#print axioms Erdos77WelchExterior.deletion_loss
#print axioms Erdos77WelchExterior.pair_or_four
