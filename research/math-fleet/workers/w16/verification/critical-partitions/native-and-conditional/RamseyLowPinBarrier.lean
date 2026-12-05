prelude
import RamseyFreeCliqueCovariance

namespace Erdos77LocalWalsh

open Erdos77Binary (Cube total total_mono)
open Erdos77BinarySwitch (sum_add)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Table Mask Monochrome size)
open Erdos77CliqueIndependence (monoFamily monoFamily_total monoHit)
open Erdos77CycleGap (bit)

def countAt (n : Nat) (pin value : Mask) (F : List Mask) (x : Cube n) :=
  monoFamily n F (recode n (pinRule pin value) x)

def familyMass (n : Nat) (pin value : Mask) (F : List Mask) :=
  total n (countAt n pin value F)

def jointMass (n : Nat) (pin value : Mask) (F H : List Mask) :=
  total n (fun x => countAt n pin value F x*countAt n pin value H x)

private theorem score_append (n : Nat) (A B : List Mask) (x : Cube n) :
    monoFamily n (A++B) x=monoFamily n A x+monoFamily n B x := by
  induction A with
  | nil => simp [monoFamily]
  | cons e es ih => simp only [List.cons_append,monoFamily,ih,Int.add_assoc]

private theorem mass_append (n : Nat) (p v : Mask) (A B : List Mask) :
    familyMass n p v (A++B)=familyMass n p v A+familyMass n p v B := by
  have eq : countAt n p v (A++B)=(fun x => countAt n p v A x+countAt n p v B x) :=
    funext (fun x => score_append n A B _)
  exact (congrArg (total n) eq).trans (sum_add n _ _)

private theorem joint_left (n : Nat) (p v : Mask) (A B H : List Mask) :
    jointMass n p v (A++B) H=jointMass n p v A H+jointMass n p v B H := by
  simp only [jointMass,countAt,score_append,Int.add_mul,sum_add]

private theorem joint_right (n : Nat) (p v : Mask) (F A B : List Mask) :
    jointMass n p v F (A++B)=jointMass n p v F A+jointMass n p v F B := by
  simp only [jointMass,countAt,score_append,Int.mul_add,sum_add]

private theorem nonneg (n : Nat) (F : List Mask) (x : Cube n) : 0≤monoFamily n F x := by
  induction F with
  | nil => exact Int.le_refl 0
  | cons e es ih =>
    have b (v : Bool) : 0≤bit v := by cases v <;> decide
    exact Int.add_nonneg (Int.add_nonneg (b _) (b _)) ih

private theorem total_nonneg (n : Nat) (f : Cube n → Int) (h : ∀x,0≤f x) : 0≤total n f := by
  have t:=total_mono n h
  simpa [sum_const] using t

private theorem pos (n : Nat) : 0<(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

private theorem decomposition (D a u b v dot w : Int) (lowA:D≤a) (lowB:D≤b) (hu:0≤u) (hv:0≤v) (hw:0≤w)
    (eq : (a+u)*(b+v)+dot=a*(b+v)+u*b+w) :
    0≤(a+u-D)*(b+v-D)+dot := by
  have one:=Int.mul_nonneg (show 0≤a-D by omega) (show 0≤b-D by omega)
  have two:=Int.mul_nonneg (show 0≤a-D by omega) hv
  have three:=Int.mul_nonneg hu (show 0≤b-D by omega)
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub] at eq one two three ⊢
  omega

private theorem each_append (n : Nat) (G : Table) (c : Bool) (A B : List Mask)
    (ha : ∀e∈A,Monochrome n G c e) (hb : ∀e∈B,Monochrome n G c e) :
    ∀e∈A++B,Monochrome n G c e := by
  intro e h
  exact (List.mem_append.mp h).elim (ha e) (hb e)

/-- Enough mass on unpinned members of each opposite family makes all
three partial-coloring inequalities automatic, regardless of the other cliques. -/
theorem enough_free_mass (n : Nat) (G : Table) (F U H V : List Mask)
    (redF : ∀e∈F,Monochrome n G true e) (redU : ∀e∈U,Monochrome n G true e)
    (blueH : ∀e∈H,Monochrome n G false e) (blueV : ∀e∈V,Monochrome n G false e)
    (p v : Mask) (uf : Unpinned n p F) (uh : Unpinned n p H)
    (mf : (2:Int)^n≤familyMass n p v F) (mh : (2:Int)^n≤familyMass n p v H) :
    (2:Int)^n≤familyMass n p v (F++U) ∧ (2:Int)^n≤familyMass n p v (H++V) ∧
    0≤certificate n p (countAt n p v (F++U)) (countAt n p v (H++V)) := by
  let D:=(2:Int)^n
  let dot:=overVertices n (fun i => if p i then 0 else
    childDifference n (countAt n p v (F++U)) i*childDifference n (countAt n p v (H++V)) i)
  have red:=each_append n G true F U redF redU
  have blue:=each_append n G false H V blueH blueV
  have full : D*jointMass n p v (F++U) (H++V)=familyMass n p v (F++U)*familyMass n p v (H++V)+dot :=
    clique_child_covariance n G (F++U) (H++V) red blue p v
  have left : D*jointMass n p v F (H++V)=familyMass n p v F*familyMass n p v (H++V) :=
    unpinned_clique_covariance n G F (H++V) redF blue p v (Or.inl uf)
  have right : D*jointMass n p v U H=familyMass n p v U*familyMass n p v H :=
    unpinned_clique_covariance n G U H redU blueH p v (Or.inr uh)
  have nu:=total_nonneg n (countAt n p v U) (fun x => nonneg n U _)
  have nv:=total_nonneg n (countAt n p v V) (fun x => nonneg n V _)
  have nj:=total_nonneg n _ (fun x : Cube n => Int.mul_nonneg (nonneg n U (recode n (pinRule p v) x))
    (nonneg n V (recode n (pinRule p v) x)))
  change 0≤familyMass n p v U at nu
  change 0≤familyMass n p v V at nv
  change 0≤jointMass n p v U V at nj
  rw [joint_left,joint_right n p v U,Int.mul_add,Int.mul_add,left,right,
    mass_append n p v F,mass_append n p v H] at full
  refine ⟨by rw [mass_append]; omega,by rw [mass_append]; omega,?_⟩
  change 0≤(familyMass n p v (F++U)-D)*(familyMass n p v (H++V)-D)+dot
  rw [mass_append,mass_append]
  apply decomposition D _ _ _ _ dot (D*jointMass n p v U V) mf mh nu nv
    (Int.mul_nonneg (Int.le_of_lt (pos n)) nj)
  omega

/-- At least 2^(r-1) unpinned r-cliques already give unit mean. -/
theorem unpinned_count_mass (n k : Nat) (F : List Mask) (p v : Mask)
    (free : Unpinned n p F) (rank : ∀e∈F,size n e=k+1) (fits:k+1≤n)
    (count : (2:Int)^k≤(F.length:Int)) :
    (2:Int)^n≤familyMass n p v F := by
  have f : countAt n p v F=monoFamily n F :=
    funext (fun x => unpinned_family_score n p v F x free)
  rw [familyMass,f]
  have m:=monoFamily_total n (k+1) F rank fits
  rw [Int.pow_succ] at m
  have a:=Int.mul_le_mul_of_nonneg_right count (Int.le_of_lt (pos n))
  apply Int.le_of_not_gt
  intro bad
  have c:=Int.mul_neg_of_pos_of_neg (pos k) (show total n (monoFamily n F)-(2:Int)^n<0 by omega)
  rw [Int.mul_sub] at c
  rw [Int.mul_comm ((2:Int)^k) 2,Int.mul_assoc] at m
  omega

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.enough_free_mass
#print axioms Erdos77LocalWalsh.unpinned_count_mass
