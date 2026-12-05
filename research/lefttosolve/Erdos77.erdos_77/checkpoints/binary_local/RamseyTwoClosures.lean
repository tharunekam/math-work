prelude
import RamseyHarris

namespace Erdos77Harris

open Erdos77Binary (Cube)
open Erdos77CubeWalk (distance family_bound)
open Erdos77ExtensionRows (Mask size wordRow word_distance)

noncomputable def truth (P : Prop) : Bool := @ite Bool P (Classical.propDecidable P) true false

theorem holds (P : Prop) : truth P=true ↔ P := by unfold truth; split <;> simp_all

noncomputable def upper (n : Nat) (F : Cube n → Bool) (x : Cube n) : Bool :=
  truth (∃w,F w=true ∧ Below n w x)

noncomputable def lower (n : Nat) (F : Cube n → Bool) (x : Cube n) : Bool :=
  truth (∃w,F w=true ∧ Below n x w)

theorem below_entry (n : Nat) {x y : Cube n} (h : Below n x y) (i : Nat) (hi : i<n) :
    wordRow n x i=true → wordRow n y i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    by_cases e : i=n
    · simpa [wordRow,e] using h.1
    · simpa [wordRow,e] using ih h.2 (by omega)

private theorem common_bit : ∀c x y u : Bool, (u=true → x=c ∧ y=c) →
    (if x ^^ y then 1 else 0)+(if u then 1 else 0)≤1 := by decide

private theorem common_distance (n : Nat) (c : Bool) (x y s : Mask)
    (same : ∀i,i<n → s i=true → x i=c ∧ y i=c) :
    size n (fun i => x i ^^ y i)+size n s≤n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have p:=ih (fun i hi => same i (by omega))
    have h:=common_bit c (x n) (y n) (s n) (same n (by omega))
    simp only [size]
    omega

private theorem multiply_bounds {q m u d f a b : Int} (q0 : 0≤q) (mpos : 0<m)
    (u0 : 0≤u) (d0 : 0≤d) (joint : m*f≤u*d) (ub : q*u≤a*m) (db : q*d≤b*m) :
    (q*q)*f≤(a*b)*m := by
  have p : q*q*(m*f)≤q*q*(u*d) := Int.mul_le_mul_of_nonneg_left joint (Int.mul_nonneg q0 q0)
  have v:=Int.le_trans (Int.mul_le_mul_of_nonneg_right ub (Int.mul_nonneg q0 d0))
    (Int.mul_le_mul_of_nonneg_left db (Int.le_trans (Int.mul_nonneg q0 u0) ub))
  have combined : m*((q*q)*f)≤m*((a*b)*m) := by
    calc
      _ = q*q*(m*f) := by simp only [Int.mul_left_comm,Int.mul_comm]
      _ ≤ q*q*(u*d) := p
      _ = (q*u)*(q*d) := by simp only [Int.mul_left_comm,Int.mul_comm]
      _ ≤ (a*m)*(b*m) := v
      _ = m*((a*b)*m) := by simp only [Int.mul_left_comm,Int.mul_comm]
  by_cases done : (q*q)*f≤(a*b)*m
  · exact done
  · have bad:=Int.mul_lt_mul_of_pos_left (show (a*b)*m<(q*q)*f by omega) mpos
    omega

/-- Red and blue common-coordinate constraints may be used separately.
Opposite monotonicity of the upward and downward closures multiplies their
one-sided diameter bounds. -/
theorem two_sided_bound (n r b : Nat) (F : Cube n → Bool)
    (rp : 0<r) (bp : 0<b) (rr : r≤n+1) (br : b≤n+1)
    (red : ∀x y,F x=true → F y=true → ∃s : Mask, size n s=r ∧
      ∀i,i<n → s i=true → wordRow n x i=true ∧ wordRow n y i=true)
    (blue : ∀x y,F x=true → F y=true → ∃s : Mask, size n s=b ∧
      ∀i,i<n → s i=true → wordRow n x i=false ∧ wordRow n y i=false) :
    (((n+n:Nat):Int)*((n+n:Nat):Int))*population n F≤
      (((n:Int)+1-r)*((n:Int)+1-b))*(2:Int)^n := by
  let U:=upper n F
  let D:=lower n F
  have up (x y : Cube n) (xy : Below n x y) (good : U x=true) : U y=true := by
    obtain ⟨w,ok,wx⟩:=(holds _).mp good
    exact (holds _).mpr ⟨w,ok,below_trans n wx xy⟩
  have dn (x y : Cube n) (xy : Below n x y) (good : D y=true) : D x=true := by
    obtain ⟨w,ok,yw⟩:=(holds _).mp good
    exact (holds _).mpr ⟨w,ok,below_trans n xy yw⟩
  have udiam (x y : Cube n) (ux : U x=true) (uy : U y=true) : distance n x y+r≤n := by
    obtain ⟨v,fv,vx⟩:=(holds _).mp ux
    obtain ⟨w,fw,wy⟩:=(holds _).mp uy
    obtain ⟨s,sz,agree⟩:=red v w fv fw
    have h:=common_distance n true (wordRow n x) (wordRow n y) s (fun i hi si =>
      ⟨below_entry n vx i hi (agree i hi si).1,below_entry n wy i hi (agree i hi si).2⟩)
    simpa only [word_distance,sz] using h
  have ddiam (x y : Cube n) (dx : D x=true) (dy : D y=true) : distance n x y+b≤n := by
    obtain ⟨v,fv,xv⟩:=(holds _).mp dx
    obtain ⟨w,fw,yw⟩:=(holds _).mp dy
    obtain ⟨s,sz,agree⟩:=blue v w fv fw
    have no (z h : Cube n) (zh : Below n z h) (i : Nat) (hi : i<n) (e : wordRow n h i=false) :
        wordRow n z i=false := by
      cases a : wordRow n z i with
      | false => rfl
      | true => have impossible:=below_entry n zh i hi a
                rw [e] at impossible
                contradiction
    have h:=common_distance n false (wordRow n x) (wordRow n y) s (fun i hi si =>
      ⟨no x v xv i hi (agree i hi si).1,no y w yw i hi (agree i hi si).2⟩)
    simpa only [word_distance,sz] using h
  have inc : population n F≤population n (fun x => U x && D x) := by
    apply population_le
    intro x fx
    exact Bool.and_eq_true_iff.mpr ⟨(holds _).mpr ⟨x,fx,below_refl n x⟩,(holds _).mpr ⟨x,fx,below_refl n x⟩⟩
  have power : 0<(2:Int)^n := Int.pow_pos (by decide)
  have joint:=Int.le_trans (Int.mul_le_mul_of_nonneg_left inc (Int.le_of_lt power)) (opposed_harris n U D up dn)
  exact multiply_bounds (by omega) power (population_nonnegative n U) (population_nonnegative n D)
    joint (family_bound n r rp rr U udiam) (family_bound n b bp br D ddiam)

end Erdos77Harris

#print axioms Erdos77Harris.two_sided_bound
