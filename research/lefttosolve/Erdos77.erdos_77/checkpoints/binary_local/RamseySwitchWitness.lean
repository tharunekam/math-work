prelude
import RamseySwitchKernel

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot total total_one total_mono mass)
open Erdos77BinarySwitch (sum_add)

def ones : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (true,ones n)

private theorem dot_ones (n : Nat) (x : Cube n) : dot n x (ones n)=dot n x x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨p,x⟩
    change ((p && true) ^^ dot n x (ones n))=((p && p) ^^ dot n x x)
    rw [ih]
    cases p <;> rfl

private theorem kernel_mem {n : Nat} (s : List (Cube n)) {u x : Cube n} (h : kernel n s u)
    (hx : x∈s) : dot n u x=false := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a s ih =>
    rcases List.mem_cons.mp hx with e|r
    · cases e; exact h.1
    · exact ih h.2 r

theorem mass_marked (n : Nat) (f : Cube n → Bool) (e : Bool) :
    mass n (fun x => f x=e)=count n f e := by
  have bit_eq (x : Cube n) : indicator (f x=e)=(if f x=e then 1 else 0) := by
    by_cases h : f x=e <;> simp [indicator,h]
  change total n (fun x => indicator (f x=e))=_
  rw [funext bit_eq]; rfl

/-- There is an even, ordinary, nonzero mask annihilating all exceptional
points as soon as their number is at most 18 in dimension at least 36. -/
theorem ordinary_mask (n : Nat) (f : Cube n → Bool) (e : Bool) (wide : 36≤n)
    (small : count n f e≤18) :
    ∃u, u≠origin n ∧ f u≠e ∧ dot n u u=false ∧ ∀x, f x=e → dot n u x=false := by
  classical
  let s:=marked n f e
  let masks:=ones n::s
  have q:=kernel_bound n masks
  have slen : s.length≤18 := by
    have h : (s.length:Int)=count n f e := marked_length n f e
    omega
  have mlen : masks.length≤19 := by change s.length+1≤19; omega
  have qmin : (68719476736:Int)≤(2:Int)^n :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_of_le (a:=2) (by decide) wide)
  have fac : (2:Int)^masks.length≤524288 :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_of_le (a:=2) (by decide) mlen)
  apply Classical.byContradiction
  intro no
  have pt (u : Cube n) : indicator (kernel n masks u)≤
      (if u=origin n then 1 else 0)+indicator (f u=e) := by
    by_cases h : kernel n masks u
    · have alt : u=origin n ∨ f u=e := by
        by_cases z : u=origin n
        · exact Or.inl z
        · apply Or.inr
          apply Classical.byContradiction
          intro reg
          have even : dot n u u=false := (dot_ones n u).symm.trans h.1
          exact no ⟨u,z,reg,even,fun x hx => kernel_mem s h.2 ((mem_marked n f e x).2 hx)⟩
      rw [indicator,if_pos h]
      rcases alt with hz|ht
      · rw [if_pos hz]
        unfold indicator
        split <;> decide
      · rw [indicator,if_pos ht]
        split <;> decide
    · rw [indicator,if_neg h]
      unfold indicator
      split <;> split <;> decide
  have le:=total_mono n pt
  rw [sum_add,sum_single] at le
  change mass n (kernel n masks)≤1+mass n (fun u => f u=e) at le
  rw [mass_marked] at le
  have upper : mass n (kernel n masks)≤19 := by omega
  have mul:=Int.mul_le_mul_of_nonneg_left upper (show (0:Int)≤(2:Int)^masks.length from Int.pow_nonneg (by decide))
  have limit:=Int.mul_le_mul_of_nonneg_right fac (show (0:Int)≤19 by decide)
  omega

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.mass_marked
#print axioms Erdos77SwitchRigidity.ordinary_mask
