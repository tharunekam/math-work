prelude
import BinaryBent
import BinaryTripleException

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot total total_one total_mono mass)
open Erdos77BinarySwitch (phase sum_add sum_scale)

theorem sum_const (n : Nat) (c : Int) : total n (fun _ => c)=(2:Int)^n*c := by
  have h:=sum_scale n c (fun _ => 1)
  simp only [Int.mul_one,total_one] at h
  exact h.trans (Int.mul_comm _ _)

theorem sum_diff (n : Nat) (f g : Cube n → Int) :
    total n (fun x => f x-g x)=total n f-total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem sum_single (n : Nat) (u : Cube n) (c : Int) :
    total n (fun x => @ite Int (x=u) (Classical.propDecidable _) c 0)=c := by
  classical
  induction n with
  | zero => cases u; exact if_pos rfl
  | succ n ih =>
    rcases u with ⟨p,u⟩
    let delta (P : Prop) := @ite Int P (Classical.propDecidable _) c 0
    have same (e : Bool) : (fun x : Cube n => delta ((e,x)=(e,u)))=(fun x => delta (x=u)) :=
      funext fun x => congrArg delta (propext ⟨fun h => congrArg Prod.snd h,fun h => congrArg (fun y => (e,y)) h⟩)
    have diff (e b : Bool) (h : e≠b) : (fun x : Cube n => delta ((e,x)=(b,u)))=(fun _ => 0) := by
      funext x
      exact if_neg (fun z => h (congrArg Prod.fst z))
    cases p
    · change total n (fun x => delta ((false,x)=(false,u)))+total n (fun x => delta ((true,x)=(false,u)))=c
      rw [same,diff true false (by decide),sum_const,Int.mul_zero,Int.add_zero]
      exact ih u
    · change total n (fun x => delta ((false,x)=(true,u)))+total n (fun x => delta ((true,x)=(true,u)))=c
      rw [diff false true (by decide),same,sum_const,Int.mul_zero,Int.zero_add]
      exact ih u

theorem dot_zero (n : Nat) (x : Cube n) : dot n (origin n) x=false := by
  induction n with
  | zero => rfl
  | succ n ih => rcases x with ⟨p,x⟩; simp [dot,origin,ih]

/-- The (unnormalized) Walsh transform of an arbitrary integer cube signal. -/
def walsh (n : Nat) (f : Cube n → Int) (u : Cube n) : Int :=
  total n (fun x => phase (dot n u x)*f x)

private theorem walsh0 (n : Nat) (f : Cube (n+1) → Int) (u : Cube n) :
    walsh (n+1) f (false,u)=walsh n (fun x => f (false,x)) u+walsh n (fun x => f (true,x)) u := by
  unfold walsh
  simp only [total,dot,Bool.false_and,Bool.false_xor]

private theorem walsh1 (n : Nat) (f : Cube (n+1) → Int) (u : Cube n) :
    walsh (n+1) f (true,u)=walsh n (fun x => f (false,x)) u-walsh n (fun x => f (true,x)) u := by
  have neg (x : Cube n) : phase (dot (n+1) (true,u) (true,x))*f (true,x)=
      (-1)*(phase (dot n u x)*f (true,x)) := by
    simp only [dot,Bool.true_and]
    cases dot n u x <;> simp [phase]
  have left (x : Cube n) : phase (dot (n+1) (true,u) (false,x))*f (false,x)=phase (dot n u x)*f (false,x) := by
    simp only [dot,Bool.true_and,Bool.false_xor]
  unfold walsh
  change total n (fun x => phase (dot (n+1) (true,u) (false,x))*f (false,x))+
    total n (fun x => phase (dot (n+1) (true,u) (true,x))*f (true,x))=_
  rw [funext left,funext neg,sum_scale]
  dsimp only
  omega

/-- Exact Parseval identity over the binary cube, with no spectral assumptions. -/
theorem walsh_energy (n : Nat) (f : Cube n → Int) :
    total n (fun u => walsh n f u*walsh n f u)=(2:Int)^n*total n (fun x => f x*f x) := by
  induction n with
  | zero => change (1*f ())*(1*f ())=1*(f ()*f ()); simp
  | succ n ih =>
    let F (p : Bool) (u : Cube n) := walsh n (fun x => f (p,x)) u
    have pt (u : Cube n) : walsh (n+1) f (false,u)*walsh (n+1) f (false,u)+
        walsh (n+1) f (true,u)*walsh (n+1) f (true,u)=2*(F false u*F false u+F true u*F true u) := by
      rw [walsh0,walsh1]
      change (F false u+F true u)*(F false u+F true u)+(F false u-F true u)*(F false u-F true u)=_
      simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
      omega
    change total n (fun u => walsh (n+1) f (false,u)*walsh (n+1) f (false,u))+
      total n (fun u => walsh (n+1) f (true,u)*walsh (n+1) f (true,u))=_
    rw [←sum_add,funext pt,sum_scale,sum_add]
    dsimp only [F]
    rw [ih,ih,Int.pow_succ]
    change 2*((2:Int)^n*total n (fun x => f (false,x)*f (false,x))+
      (2:Int)^n*total n (fun x => f (true,x)*f (true,x)))=(2:Int)^n*2*(_+_)
    rw [←Int.mul_add,Int.mul_comm ((2:Int)^n) 2,Int.mul_assoc]

noncomputable def count (n : Nat) (f : Cube n → Bool) (b : Bool) : Int :=
  total n (fun x => if f x=b then 1 else 0)

private theorem squares_mono {x B : Int} (lo : -B≤x) (hi : x≤B) (zero : 0≤B) : x*x≤B*B := by
  have mono (t : Int) (t0 : 0≤t) (tB : t≤B) : t*t≤B*B :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right tB t0) (Int.mul_le_mul_of_nonneg_left tB zero)
  by_cases h : 0≤x
  · exact mono x h hi
  · simpa only [Int.neg_mul_neg] using mono (-x) (by omega) (by omega)

/-- A switch whose nonzero Walsh frequencies have amplitude at most B has a
minority class of at most B²/2 vertices. The estimate is independent of n. -/
theorem sparse_switch (n : Nat) (f : Cube n → Bool) (B : Int) (B0 : 0≤B)
    (cap : ∀u, u≠origin n → -B≤walsh n (fun x => phase (f x)) u ∧ walsh n (fun x => phase (f x)) u≤B) :
    ∃b : Bool, 2*count n f b≤B*B := by
  classical
  let Q:=(2:Int)^n
  let p:=count n f false
  let m:=count n f true
  let W := walsh n (fun x => phase (f x))
  have qpos : 0<Q := Int.pow_pos (by decide)
  have pw (x : Cube n) : (if f x=false then (1:Int) else 0)+(if f x=true then 1 else 0)=1 := by cases f x <;> rfl
  have totalPM : p+m=Q := by
    change total n _+total n _=(2:Int)^n
    rw [←sum_add,funext pw,total_one]
  have point0 (x : Cube n) : phase (dot n (origin n) x)*phase (f x)=
      (if f x=false then 1 else 0)-(if f x=true then 1 else 0) := by
    rw [dot_zero]; cases f x <;> rfl
  have at0 : W (origin n)=p-m := by
    change total n _=_
    rw [funext point0,sum_diff]
    rfl
  have ss (x : Cube n) : phase (f x)*phase (f x)=1 := by cases f x <;> rfl
  have en : total n (fun u => W u*W u)=Q*Q := by
    rw [show total n (fun u => W u*W u)=_ from walsh_energy n (fun x => phase (f x)),funext ss,total_one]
  have cutoff (u : Cube n) : W u*W u ≤ B*B + (if u=origin n then (p-m)*(p-m)-B*B else 0) := by
    by_cases eq : u=origin n
    · subst u; rw [if_pos rfl,at0]; omega
    · rw [if_neg eq,Int.add_zero]
      exact squares_mono (cap u eq).1 (cap u eq).2 B0
  have sq:=total_mono n cutoff
  rw [sum_add,sum_const,sum_single,en] at sq
  change Q*Q≤Q*(B*B)+((p-m)*(p-m)-B*B) at sq
  have prod : 4*(p*m)≤Q*(B*B)-B*B := by
    rw [←totalPM] at sq
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm m p] at sq
    rw [←totalPM,Int.add_mul]
    omega
  have bnonneg:=Int.mul_nonneg B0 B0
  have small (a b : Int) (eq : a+b=Q) (ab : a≤b) (a0 : 0≤a) (prod : 4*(a*b)≤Q*(B*B)-B*B) :
      2*a≤B*B := by
    have h:=Int.mul_le_mul_of_nonneg_left ab a0
    have qa : Q*(2*a)=2*(a*a+a*b) := by
      rw [←eq,show 2*a=a+a by omega,Int.mul_add,Int.add_mul,Int.mul_comm b a]
      omega
    have le : Q*(2*a)≤Q*(B*B) := by rw [qa]; omega
    apply Classical.byContradiction; intro no
    have v:=Int.mul_lt_mul_of_pos_left (show B*B<2*a by omega) qpos
    omega
  have cn (b : Bool) : 0≤count n f b := by
    have h:=total_mono n (fun x => show (0:Int)≤(if f x=b then 1 else 0) by split <;> decide)
    rw [sum_const,Int.mul_zero] at h
    exact h
  by_cases pm : p≤m
  · exact ⟨false,small p m totalPM pm (cn false) prod⟩
  · have mp : m+p=Q := by omega
    rw [Int.mul_comm p m] at prod
    exact ⟨true,small m p mp (by omega) (cn true) prod⟩

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.walsh_energy
#print axioms Erdos77SwitchRigidity.sparse_switch
