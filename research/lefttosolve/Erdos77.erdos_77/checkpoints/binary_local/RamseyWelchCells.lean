prelude
import RamseyWelchFour

namespace Erdos77WelchCells

open Erdos77TripleEnergy (total total_add total_constant total_congr)
open Erdos77Welch (dot four square_order_four)

def phase : Bool → Int | false => 1 | true => -1

private def bit (b s : Bool) : Int := if s=b then 1 else 0
private def parity (a b c d : Bool) : Bool := ((a ^^ b) ^^ c) ^^ d
private def lastBit (e p q r : Bool) : Bool := ((e ^^ p) ^^ q) ^^ r
private def oneCell (p q r s a b c d : Bool) : Int :=
  if p=a ∧ q=b ∧ r=c ∧ s=d then 1 else 0

/-- The number of columns realizing exactly the indicated ordered four colors. -/
def cell (n : Nat) (a b c d : Nat → Bool) (p q r s : Bool) : Int :=
  total n (fun x => oneCell p q r s (a x) (b x) (c x) (d x))

private def bsum (f : Bool → Int) := f false+f true
private def sum3 (f : Bool → Bool → Bool → Int) : Int := bsum (fun p => bsum (fun q => bsum (f p q)))

private theorem sum3_mono {f g : Bool → Bool → Bool → Int} (le : ∀p q r, f p q r≤g p q r) :
    sum3 f≤sum3 g := by
  exact Int.add_le_add
    (Int.add_le_add (Int.add_le_add (le false false false) (le false false true))
      (Int.add_le_add (le false true false) (le false true true)))
    (Int.add_le_add (Int.add_le_add (le true false false) (le true false true))
      (Int.add_le_add (le true true false) (le true true true)))

private theorem sum3_swap (n : Nat) (f : Bool → Bool → Bool → Nat → Int) :
    sum3 (fun p q r => total n (f p q r))=total n (fun x => sum3 (fun p q r => f p q r x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum3 (fun p q r => total n (f p q r)+f p q r n) =
      total n (fun x => sum3 (fun p q r => f p q r x))+sum3 (fun p q r => f p q r n)
    rw [←ih]
    dsimp only [sum3,bsum]
    omega

private theorem point : ∀e a b c d : Bool,
    sum3 (fun p q r => oneCell p q r (lastBit e p q r) a b c d)=bit e (parity a b c d) := by decide

private theorem parity_bound (n : Nat) (a b c d : Nat → Bool) (D : Int)
    (bound : ∀p q r s, 16*cell n a b c d p q r s ≤ (n:Int)+D) (e : Bool) :
    2*total n (fun x => bit e (parity (a x) (b x) (c x) (d x)))≤(n:Int)+D := by
  let f (p q r : Bool) := cell n a b c d p q r (lastBit e p q r)
  have h:=sum3_mono (fun p q r => bound p q r (lastBit e p q r))
  have lhs : sum3 (fun p q r => 16*f p q r)=16*sum3 f := by
    simp only [sum3,bsum,Int.mul_add]
  have rhs : sum3 (fun _ _ _ => (n:Int)+D)=8*((n:Int)+D) := by dsimp only [sum3,bsum]; omega
  change sum3 (fun p q r => 16*f p q r)≤sum3 (fun _ _ _ => (n:Int)+D) at h
  rw [lhs,rhs] at h
  have sz : sum3 f=total n (fun x => bit e (parity (a x) (b x) (c x) (d x))) := by
    unfold f cell
    rw [sum3_swap]
    apply total_congr
    intro x _
    exact point e (a x) (b x) (c x) (d x)
  rw [sz] at h
  omega

theorem four_bounds_of_cells (n : Nat) (a b c d : Nat → Bool) (D : Int)
    (bound : ∀p q r s, 16*cell n a b c d p q r s≤(n:Int)+D) :
    let h:=total n (fun x => (phase (a x)*phase (b x))*(phase (c x)*phase (d x)))
    (-D≤h ∧ h≤D) := by
  let f (x : Nat) := parity (a x) (b x) (c x) (d x)
  let z (x : Nat) := (phase (a x)*phase (b x))*(phase (c x)*phase (d x))
  have hp:=parity_bound n a b c d D bound false
  have hm:=parity_bound n a b c d D bound true
  have all : total n (fun x => bit false (f x))+total n (fun x => bit true (f x))=(n:Int) := by
    rw [←total_add]
    have pt (x : Nat) (_ : x<n) : bit false (f x)+bit true (f x)=1 := by cases f x <;> rfl
    rw [total_congr pt,total_constant,Int.mul_one]
  have diff : total n z+total n (fun x => bit true (f x))=total n (fun x => bit false (f x)) := by
    rw [←total_add]
    apply total_congr
    intro x _
    unfold f z
    cases a x <;> cases b x <;> cases c x <;> cases d x <;> rfl
  change 2*total n (fun x => bit false (f x))≤(n:Int)+D at hp
  change 2*total n (fun x => bit true (f x))≤(n:Int)+D at hm
  change -D≤total n z ∧ total n z≤D
  omega

private theorem sq_cap {h D : Int} (lo : -D≤h) (hi : h≤D) (d0 : 0≤D) : h*h≤D*D := by
  have mono (x : Int) (x0 : 0≤x) (xD : x≤D) : x*x≤D*D :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right xD x0) (Int.mul_le_mul_of_nonneg_left xD d0)
  by_cases h0 : 0≤h
  · exact mono h h0 hi
  · have t:=mono (-h) (by omega) (by omega)
    simpa only [Int.neg_mul_neg] using t

/-- Uniform pair correlation, combined with a sufficiently large square order,
forces an oversized mixed four-pin cell through the specified two anchors.
The column domain here includes the anchor columns themselves. -/
theorem oversized_cell {n : Nat} (hn : 9≤n) (a : Nat → Nat → Bool) (D : Int)
    (d0 : 0≤D) (small : 4*(D*D)≤(n:Int))
    (pair : ∀i, i<n → ∀j, j<n → i≠j →
      let h:=dot n (fun x => phase (a i x)) (fun x => phase (a j x))
      h*h≤D*D) :
    ∃ u, u<n-2 ∧ ∃ v, v<n-2 ∧ u≠v ∧ ∃ p q r s,
      (n:Int)+D < 16*cell n (a 0) (a (u+2)) (a 1) (a (v+2)) p q r s := by
  let A (i x : Nat) := phase (a i x)
  have sg (i : Nat) (_ : i<n) (x : Nat) (_ : x<n) : A i x=1 ∨ A i x= -1 := by
    unfold A
    cases a i x <;> decide
  obtain ⟨u,hu,v,hv,ne,big⟩:=square_order_four hn A (D*D) (Int.mul_nonneg d0 d0) small sg pair
  refine ⟨u,hu,v,hv,ne,?_⟩
  apply Classical.byContradiction
  intro no
  have cap (p q r s : Bool) : 16*cell n (a 0) (a (u+2)) (a 1) (a (v+2)) p q r s≤(n:Int)+D := by
    by_cases h : (n:Int)+D <16*cell n (a 0) (a (u+2)) (a 1) (a (v+2)) p q r s
    · exact (no ⟨p,q,r,s,h⟩).elim
    · omega
  have bounds:=four_bounds_of_cells n (a 0) (a (u+2)) (a 1) (a (v+2)) D cap
  have h:=sq_cap bounds.1 bounds.2 d0
  exact (Int.not_lt.mpr h) big

end Erdos77WelchCells

#print axioms Erdos77WelchCells.four_bounds_of_cells
#print axioms Erdos77WelchCells.oversized_cell
