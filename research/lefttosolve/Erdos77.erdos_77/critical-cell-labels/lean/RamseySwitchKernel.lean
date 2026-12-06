prelude
import RamseySwitchGraph
import Init.Data.List.Lemmas

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot add dot_xor total total_one total_mono mass)
open Erdos77BinarySwitch (sum_add)

def kernel (n : Nat) : List (Cube n) → Cube n → Prop
  | [], _ => True
  | a::s, x => dot n x a=false ∧ kernel n s x

theorem total_translate (n : Nat) (v : Cube n) (g : Cube n → Int) :
    total n (fun x => g (add n x v))=total n g := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    rcases v with ⟨b,v⟩
    cases b
    · change total n (fun x => g (false ^^ false,add n x v))+total n (fun x => g (true ^^ false,add n x v))=_
      rw [ih v (fun x => g (false ^^ false,x)),ih v (fun x => g (true ^^ false,x))]
      rfl
    · change total n (fun x => g (false ^^ true,add n x v))+total n (fun x => g (true ^^ true,add n x v))=_
      rw [ih v (fun x => g (false ^^ true,x)),ih v (fun x => g (true ^^ true,x))]
      exact Int.add_comm _ _

private theorem kernel_translate (n : Nat) (s : List (Cube n)) (v : Cube n) (hv : kernel n s v) (x : Cube n) :
    kernel n s (add n x v) ↔ kernel n s x := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (dot n (add n x v) a=false ∧ kernel n s (add n x v)) ↔ (dot n x a=false ∧ kernel n s x)
    rw [dot_xor,hv.1,Bool.xor_false,ih hv.2]

theorem mass_nonneg (n : Nat) (P : Cube n → Prop) : 0≤mass n P := by
  have h:=total_mono n (fun x => show (0:Int)≤indicator (P x) by unfold indicator; split <;> decide)
  rwa [sum_const,Int.mul_zero] at h

private theorem halve (n : Nat) (s : List (Cube n)) (a : Cube n) :
    mass n (kernel n s)≤2*mass n (kernel n (a::s)) := by
  classical
  by_cases cut : ∃v, kernel n s v ∧ dot n v a=true
  · obtain ⟨v,hv,ha⟩:=cut
    have pt (x : Cube n) : indicator (kernel n (a::s) x)+indicator (kernel n (a::s) (add n x v))=
        indicator (kernel n s x) := by
      change indicator (dot n x a=false ∧ kernel n s x)+indicator (dot n (add n x v) a=false ∧ kernel n s (add n x v))=_
      rw [dot_xor,ha,propext (kernel_translate n s v hv x)]
      by_cases h : kernel n s x <;> cases dot n x a <;> simp [indicator,h]
    have h:=congrArg (total n) (funext pt)
    rw [sum_add,total_translate n v (fun x => indicator (kernel n (a::s) x))] at h
    change mass n (kernel n (a::s))+mass n (kernel n (a::s))=mass n (kernel n s) at h
    omega
  · have eq : kernel n (a::s)=kernel n s := by
      funext x
      apply propext
      refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
      cases col : dot n x a with
      | false => rfl
      | true => exact False.elim (cut ⟨x,h,col⟩)
    rw [eq]
    have h:=mass_nonneg n (kernel n s)
    omega

/-- Every list of constraints leaves at least its expected binary-kernel
fraction of the entire cube, even when the list is linearly dependent. -/
theorem kernel_bound (n : Nat) (s : List (Cube n)) :
    (2:Int)^n≤(2:Int)^s.length*mass n (kernel n s) := by
  induction s with
  | nil =>
    change (2:Int)^n≤1*total n (fun _ => @ite Int True (Classical.propDecidable _) 1 0)
    simp only [if_true,total_one,Int.one_mul,Int.le_refl]
  | cons a s ih =>
    have h:=Int.mul_le_mul_of_nonneg_left (halve n s a) (show (0:Int)≤(2:Int)^s.length from Int.pow_nonneg (by decide))
    change _≤(2:Int)^(s.length+1)*mass n (kernel n (a::s))
    rw [Int.pow_succ,Int.mul_assoc]
    exact Int.le_trans ih h

/-- The exact finite support of either sign of a switching function. -/
def marked : (n : Nat) → (Cube n → Bool) → Bool → List (Cube n)
  | 0, f, b => if f ()=b then [()] else []
  | n+1,f,b => (marked n (fun x => f (false,x)) b).map (fun x => (false,x)) ++
    (marked n (fun x => f (true,x)) b).map (fun x => (true,x))

theorem mem_marked (n : Nat) (f : Cube n → Bool) (b : Bool) (x : Cube n) :
    x∈marked n f b ↔ f x=b := by
  induction n with
  | zero =>
    cases x
    by_cases h : f ()=b
    · simp [marked,h]
      exact List.Mem.head _
    · simp [marked,h]
      exact List.not_mem_nil
  | succ n ih =>
    rcases x with ⟨p,x⟩
    change (p,x) ∈ ((marked n (fun y => f (false,y)) b).map (fun y => (false,y)) ++
      (marked n (fun y => f (true,y)) b).map (fun y => (true,y))) ↔ _
    erw [List.mem_append,List.mem_map,List.mem_map]
    cases p <;> simp [ih]

theorem marked_length (n : Nat) (f : Cube n → Bool) (b : Bool) :
    ((marked n f b).length:Int)=count n f b := by
  induction n with
  | zero => by_cases h : f ()=b <;> simp [marked,count,total,h] <;> rfl
  | succ n ih =>
    change ((List.map (fun y => (false,y)) (marked n (fun y => f (false,y)) b) ++
      List.map (fun y => (true,y)) (marked n (fun y => f (true,y)) b)).length:Int)=_
    rw [List.length_append,List.length_map,List.length_map,Int.natCast_add,ih,ih]
    rfl

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.total_translate
#print axioms Erdos77SwitchRigidity.kernel_bound
#print axioms Erdos77SwitchRigidity.mem_marked
#print axioms Erdos77SwitchRigidity.marked_length
