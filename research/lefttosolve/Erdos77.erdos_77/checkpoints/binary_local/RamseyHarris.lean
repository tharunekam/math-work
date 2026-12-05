prelude
import RamseyCriticalDensity

namespace Erdos77Harris

open Erdos77Binary (Cube total total_mono)
open Erdos77CycleGap (bit)

def Below : (n : Nat) → Cube n → Cube n → Prop
  | 0,_,_ => True
  | n+1,(b,x),(c,y) => (b=true → c=true) ∧ Below n x y

theorem below_refl (n : Nat) (x : Cube n) : Below n x x := by
  induction n with
  | zero => trivial
  | succ n ih => rcases x with ⟨b,x⟩; exact ⟨id,ih x⟩

theorem below_trans (n : Nat) {x y z : Cube n} (h : Below n x y) (k : Below n y z) : Below n x z := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rcases x with ⟨a,x⟩; rcases y with ⟨b,y⟩; rcases z with ⟨c,z⟩
    exact ⟨fun p => k.1 (h.1 p),ih h.2 k.2⟩

def population (n : Nat) (f : Cube n → Bool) : Int := total n (fun x => bit (f x))

theorem population_le (n : Nat) {p q : Cube n → Bool} (le : ∀x,p x=true → q x=true) :
    population n p≤population n q := by
  apply total_mono
  intro x
  have h:=le x
  cases a : p x <;> cases b : q x <;> first | decide | (rw [a,b] at h; exact (Bool.noConfusion (h rfl)))

theorem population_nonnegative (n : Nat) (p : Cube n → Bool) : 0≤population n p := by
  induction n with
  | zero => change 0≤bit (p ()); cases p () <;> decide
  | succ n ih => exact Int.add_nonneg (ih (fun x => p (false,x))) (ih (fun x => p (true,x)))

private theorem opposed_product (p0 p1 q0 q1 : Int) (p : p0≤p1) (q : q1≤q0) :
    2*(p0*q0+p1*q1)≤(p0+p1)*(q0+q1) := by
  have h:=Int.mul_nonneg (Int.sub_nonneg.mpr p) (Int.sub_nonneg.mpr q)
  simp only [Int.sub_mul,Int.mul_sub] at h
  simp only [Int.add_mul,Int.mul_add]
  omega

/-- Harris negative correlation for one increasing and one decreasing
binary event under the uniform cube measure, without denominators. -/
theorem opposed_harris (n : Nat) (p q : Cube n → Bool)
    (up : ∀x y,Below n x y → p x=true → p y=true)
    (down : ∀x y,Below n x y → q y=true → q x=true) :
    (2:Int)^n*population n (fun x => p x && q x)≤population n p*population n q := by
  induction n with
  | zero =>
    change (2:Int)^0*bit (p () && q ())≤bit (p ())*bit (q ())
    cases p () <;> cases q () <;> decide
  | succ n ih =>
    let p0 (x : Cube n):=p (false,x)
    let p1 (x : Cube n):=p (true,x)
    let q0 (x : Cube n):=q (false,x)
    let q1 (x : Cube n):=q (true,x)
    have l:=ih p0 q0 (fun x y h => up (false,x) (false,y) ⟨id,h⟩)
      (fun x y h => down (false,x) (false,y) ⟨id,h⟩)
    have r:=ih p1 q1 (fun x y h => up (true,x) (true,y) ⟨id,h⟩)
      (fun x y h => down (true,x) (true,y) ⟨id,h⟩)
    have upP : population n p0≤population n p1 := population_le n (fun x =>
      up (false,x) (true,x) ⟨fun _ => rfl,below_refl n x⟩)
    have downQ : population n q1≤population n q0 := population_le n (fun x =>
      down (false,x) (true,x) ⟨fun _ => rfl,below_refl n x⟩)
    let j0 (x : Cube n):=p0 x && q0 x
    let j1 (x : Cube n):=p1 x && q1 x
    change (2:Int)^(n+1)*(population n j0+population n j1)≤
      (population n p0+population n p1)*(population n q0+population n q1)
    calc
      _ = 2*((2:Int)^n*population n j0+2^n*population n j1) := by
        rw [Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc,Int.mul_add]
      _ ≤ 2*(population n p0*population n q0+population n p1*population n q1) :=
        Int.mul_le_mul_of_nonneg_left (Int.add_le_add l r) (by decide)
      _ ≤ _ := opposed_product _ _ _ _ upP downQ

end Erdos77Harris

#print axioms Erdos77Harris.opposed_harris
