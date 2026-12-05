prelude
import RamseyInducedBias
import RamseyPuncturedEnergy
import RamseyWelchCells

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_add total_scale total_congr total_constant total_single correlation correlation_energy)
open Erdos77PuncturedEnergy (total_sub)
open Erdos77InducedBias (sum_mono cancel_pos)
open Erdos77WelchCells (phase)

def count (n : Nat) (bits : Nat → Bool) (e : Bool) : Int :=
  total n (fun x => if bits x=e then 1 else 0)

def score (n : Nat) (a : Nat → Nat → Bool) (f : Nat → Bool) (i : Nat) : Int :=
  correlation n (fun i x => phase (a i x)) (fun x => phase (f x)) i

def mismatch (a : Nat → Nat → Bool) (z : Nat) (f : Nat → Bool) (x : Nat) : Bool := a z x ^^ f x

private theorem square_le {x B : Int} (lo : -B≤x) (hi : x≤B) (B0 : 0≤B) : x*x≤B*B := by
  have m (y : Int) (hy : 0≤y) (hb : y≤B) : y*y≤B*B :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hb hy) (Int.mul_le_mul_of_nonneg_left hb B0)
  by_cases h : 0≤x
  · exact m x h hi
  · simpa only [Int.neg_mul_neg] using m (-x) (by omega) (by omega)

private theorem nonneg_count (n : Nat) (f : Nat → Bool) (b : Bool) : 0≤count n f b := by
  have h:=sum_mono (n:=n) (fun x _ => show (0:Int)≤(if f x=b then 1 else 0) by split <;> decide)
  rw [total_constant,Int.mul_zero] at h
  exact h

/-- A quantitative approximate case. An energy deficit D and a bound C on
all rows except one force the switching bits to concentrate near that row
or its complement, even without a group law or exact orthogonality. -/
theorem concentration (n z : Nat) (hz : z<n) (a : Nat → Nat → Bool) (f : Nat → Bool) (C D : Int)
    (C0 : 0≤C) (energy : (n:Int)*n-D≤total n (fun i => score n a f i*score n a f i))
    (bounded : ∀i, i<n → i≠z → -C≤score n a f i ∧ score n a f i≤C) :
    ∃e : Bool, (n:Int)*(2*count n (mismatch a z f) e)≤((n:Int)-1)*(C*C)+D := by
  let g:=mismatch a z f
  let p:=count n g false
  let m:=count n g true
  let W:=score n a f
  let N:=(n:Int)
  have split (x : Nat) : (if g x=false then (1:Int) else 0)+(if g x=true then 1 else 0)=1 := by cases g x <;> rfl
  have pm : p+m=N := by
    change total n _+total n _=N
    rw [←total_add,funext split,total_constant,Int.mul_one]
  have row (x : Nat) : phase (a z x)*phase (f x)=(if g x=false then 1 else 0)-(if g x=true then 1 else 0) := by
    have pw (u v : Bool) : phase u*phase v=(if (u ^^ v)=false then 1 else 0)-(if (u ^^ v)=true then 1 else 0) := by
      cases u <;> cases v <;> rfl
    exact pw (a z x) (f x)
  have ref : W z=p-m := by
    change total n _=_
    rw [funext row,total_sub]
    rfl
  have cut (i : Nat) (hi : i<n) : W i*W i ≤ C*C+(if z=i then (p-m)*(p-m)-C*C else 0) := by
    by_cases h : z=i
    · subst i
      rw [if_pos rfl,ref]; omega
    · rw [if_neg h,Int.add_zero]
      exact square_le (bounded i hi (Ne.symm h)).1 (bounded i hi (Ne.symm h)).2 C0
  have cap:=sum_mono cut
  rw [total_add,total_constant,total_single,if_pos hz] at cap
  have sq : N*N-D≤N*(C*C)+((p-m)*(p-m)-C*C) := Int.le_trans energy cap
  have prod : 4*(p*m)≤(N-1)*(C*C)+D := by
    rw [←pm] at sq
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm m p] at sq
    rw [←pm,Int.sub_mul,Int.add_mul,Int.one_mul]; omega
  have small (x y : Int) (eq : x+y=N) (xy : x≤y) (x0 : 0≤x) (h : 4*(x*y)≤(N-1)*(C*C)+D) :
      N*(2*x)≤(N-1)*(C*C)+D := by
    have a:=Int.mul_le_mul_of_nonneg_left xy x0
    have q : N*(2*x)=2*(x*x+x*y) := by
      rw [←eq,show 2*x=x+x by omega,Int.mul_add,Int.add_mul,Int.mul_comm y x]; omega
    rw [q]; omega
  by_cases h : p≤m
  · exact ⟨false,small p m pm h (nonneg_count n g false) prod⟩
  · rw [Int.mul_comm p m] at prod
    exact ⟨true,small m p (by omega) (by omega) (nonneg_count n g true) prod⟩

/-- The actual signed degree after deleting the reference vertex and the
loop. On a symmetric Boolean table it is the blue-minus-red graph degree. -/
def signedDegree (n z : Nat) (a : Nat → Nat → Bool) (f : Nat → Bool) (i : Nat) : Int :=
  total n (fun x => if x=z ∨ x=i then 0 else phase ((f i ^^ f x) ^^ a i x))

private theorem restore (n z i : Nat) (hz : z<n) (hi : i<n) (ne : i≠z) (a : Nat → Nat → Bool) (f : Nat → Bool) :
    phase (f i)*score n a f i=signedDegree n z a f i+
      phase ((f i ^^ f z) ^^ a i z)+phase ((f i ^^ f i) ^^ a i i) := by
  let t (x : Nat):=phase ((f i ^^ f x) ^^ a i x)
  have factor (x : Nat) : phase (f i)*(phase (a i x)*phase (f x))=t x := by
    unfold t; cases f i <;> cases f x <;> cases a i x <;> rfl
  have pt (x : Nat) : t x=(if x=z ∨ x=i then 0 else t x)+(if z=x then t z else 0)+(if i=x then t i else 0) := by
    by_cases u : x=z
    · subst x; simp [ne]
    by_cases v : x=i
    · subst x; simp [Ne.symm ne]
    simp [u,v,Ne.symm u,Ne.symm v]
  unfold score correlation
  rw [←total_scale,funext factor,funext pt,total_add,total_add,total_single,total_single,if_pos hz,if_pos hi]
  rfl

/-- Restoring the two deleted signs changes actual degree discrepancy by at
most two, with no assumptions on the sign table. -/
theorem score_bounds (n z : Nat) (hz : z<n) (a : Nat → Nat → Bool) (f : Nat → Bool) (B : Int)
    (deg : ∀i, i<n → i≠z → -B≤signedDegree n z a f i ∧ signedDegree n z a f i≤B) :
    ∀i, i<n → i≠z → -(B+2)≤score n a f i ∧ score n a f i≤B+2 := by
  have ph (b : Bool) : phase b=1 ∨ phase b= -1 := by cases b <;> simp [phase]
  intro i hi ne
  have d:=restore n z i hz hi ne a f
  have lo:=deg i hi ne
  have v:=ph ((f i ^^ f z) ^^ a i z)
  have v':=ph ((f i ^^ f i) ^^ a i i)
  rcases ph (f i) with h|h <;> rw [h] at d <;> simp only [Int.one_mul,Int.neg_one_mul] at d <;> omega

/-- For any Hadamard sign matrix, punctured degree balance permits only a
bounded number of discrepancies from the reference row, up to a global
complement. There is no Walsh, coordinate, or group hypothesis. -/
theorem hadamard_switch_sparse (n z : Nat) (hz : z<n) (a : Nat → Nat → Bool) (f : Nat → Bool) (B : Int)
    (B0 : 0≤B)
    (orth : ∀x, x<n → ∀y, y<n → total n (fun i => phase (a i x)*phase (a i y))=if x=y then (n:Int) else 0)
    (deg : ∀i, i<n → i≠z → -B≤signedDegree n z a f i ∧ signedDegree n z a f i≤B) :
    ∃e : Bool, 2*count n (mismatch a z f) e≤(B+2)*(B+2) := by
  have w (x : Nat) : phase (f x)*phase (f x)=1 := by cases f x <;> rfl
  have energy:=correlation_energy n (fun i x => phase (a i x)) (fun x => phase (f x)) orth
  change total n (fun i => score n a f i*score n a f i)=(n:Int)*total n (fun x => phase (f x)*phase (f x)) at energy
  rw [funext w,total_constant,Int.mul_one] at energy
  have bounded:=score_bounds n z hz a f B deg
  obtain ⟨e,h⟩:=concentration n z hz a f (B+2) 0 (by omega) (by rw [energy]; omega) bounded
  have sq:=Int.mul_nonneg (show 0≤B+2 by omega) (show 0≤B+2 by omega)
  rw [Int.sub_mul,Int.one_mul] at h
  refine ⟨e,cancel_pos (by omega) (by omega : (0:Int)<n)⟩

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.concentration
#print axioms Erdos77HadamardSwitch.score_bounds
#print axioms Erdos77HadamardSwitch.hadamard_switch_sparse
