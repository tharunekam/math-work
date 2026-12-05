prelude
import RamseyAnchorCylinder

namespace Erdos77Anchor

open Erdos77Binary (Cube origin total total_mono)
open Erdos77BinarySwitch (sum_scale)
open Erdos77CycleGap (bit)
open Erdos77Harris (population)
open Erdos77ExtensionRows (size wordRow)

private theorem bit_nonnegative (v : Bool) : 0≤bit v := by cases v <;> decide

private theorem total_zero (n : Nat) : total n (fun _ => (0:Int))=0 := by
  have h:=sum_scale n 0 (fun _ => 1)
  simpa using h

private theorem total_nonnegative (n : Nat) (f : Cube n → Int) (h : ∀x,0≤f x) : 0≤total n f := by
  have e:=total_mono n h
  simpa only [total_zero] using e

private theorem total_right (n : Nat) (c : Int) (f : Cube n → Int) :
    total n (fun x => f x*c)=total n f*c := by
  rw [funext (fun x => Int.mul_comm (f x) c),sum_scale,Int.mul_comm]

/-- A family covered by simultaneous uniform red/blue clique witnesses
has mass at most the number of witness pairs times their cylinder mass. -/
theorem joint_census (n r b : Nat) (F R B : Cube n → Bool)
    (redSize : ∀u,R u=true → size n (wordRow n u)=r)
    (blueSize : ∀v,B v=true → size n (wordRow n v)=b)
    (cover : ∀x,F x=true → ∃u v,R u=true ∧ B v=true ∧ cylinder n (wordRow n u) (wordRow n v) x=true) :
    (2:Int)^(r+b)*population n F≤(2:Int)^n*(population n R*population n B) := by
  let W:Int:=2^(r+b)
  let M:Int:=2^n
  let f (u v x : Cube n) := bit (R u)*bit (B v)*bit (cylinder n (wordRow n u) (wordRow n v) x)
  have nz (u v x : Cube n) : 0≤f u v x :=
    Int.mul_nonneg (Int.mul_nonneg (bit_nonnegative _) (bit_nonnegative _)) (bit_nonnegative _)
  have covered (x : Cube n) : bit (F x)≤total n (fun u => total n (fun v => f u v x)) := by
    cases good : F x with
    | false => exact total_nonnegative n _ (fun u => total_nonnegative n _ (fun v => nz u v x))
    | true =>
      obtain ⟨u,v,ru,bv,c⟩:=cover x good
      have a:=sum_at_le n (fun v => f u v x) (fun v => nz u v x) v
      have d:=sum_at_le n (fun u => total n (fun v => f u v x)) (fun u =>
        total_nonnegative n _ (fun v => nz u v x)) u
      have one : f u v x=1 := by simp [f,bit,ru,bv,c]
      rw [one] at a
      exact Int.le_trans a d
  have reorder :
      total n (fun x => total n (fun u => total n (fun v => f u v x)))=
      total n (fun u => total n (fun v => total n (fun x => f u v x))) := by
    rw [sum_exchange n n (fun x u => total n (fun v => f u v x))]
    exact congrArg (total n) (funext fun u => sum_exchange n n (fun x v => f u v x))
  have cell (u v : Cube n) : W*total n (fun x => f u v x)≤M*bit (R u)*bit (B v) := by
    change W*total n (fun x => (bit (R u)*bit (B v))*bit (cylinder n (wordRow n u) (wordRow n v) x))≤_
    rw [sum_scale]
    cases ru : R u <;> cases bv : B v
    · simp [bit]
    · simp [bit]
    · simp [bit]
    · have h:=cylinder_bound n (wordRow n u) (wordRow n v)
      rw [redSize u ru,blueSize v bv] at h
      simpa [bit,population,W,M] using h
  have moved :
      W*total n (fun u => total n (fun v => total n (fun x => f u v x)))=
        total n (fun u => total n (fun v => W*total n (fun x => f u v x))) := by
    rw [←sum_scale]
    exact congrArg (total n) (funext fun u => (sum_scale n W (fun v => total n (fun x => f u v x))).symm)
  have sumPair :
      total n (fun u => total n (fun v => M*bit (R u)*bit (B v)))=M*(population n R*population n B) := by
    have inner (u : Cube n) : total n (fun v => M*bit (R u)*bit (B v))=(M*bit (R u))*population n B :=
      sum_scale n _ _
    rw [funext inner,total_right,sum_scale,Int.mul_assoc]
    rfl
  have h:=Int.mul_le_mul_of_nonneg_left (total_mono n covered) (show 0≤W from Int.le_of_lt (Int.pow_pos (by decide)))
  rw [reorder,moved] at h
  have h2:=total_mono n (fun u => total_mono n (cell u))
  rw [sumPair] at h2
  exact Int.le_trans h h2

end Erdos77Anchor

#print axioms Erdos77Anchor.joint_census
