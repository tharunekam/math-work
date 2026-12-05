prelude
import RamseySwitchKernel
import Init.Data.Function
import Init.Data.List.Pairwise

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube total total_one)
open Erdos77BinarySwitch (sum_add)

theorem marked_nodup (n : Nat) (f : Cube n → Bool) (b : Bool) : (marked n f b).Nodup := by
  induction n with
  | zero =>
    by_cases h : f ()=b
    · rw [marked,if_pos h]; exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩
    · rw [marked,if_neg h]; exact List.nodup_nil
  | succ n ih =>
    let l:=marked n (fun x => f (false,x)) b
    let r:=marked n (fun x => f (true,x)) b
    change ((l.map (fun x => (false,x))) ++ (r.map (fun x => (true,x)))).Nodup
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ h e => h (congrArg Prod.snd e)) (ih (fun x => f (false,x))),
      List.Pairwise.map _ (fun _ _ h e => h (congrArg Prod.snd e)) (ih (fun x => f (true,x))),?_⟩
    intro x hx y hy eq
    rcases List.mem_map.mp hx with ⟨i,_,rfl⟩
    rcases List.mem_map.mp hy with ⟨j,_,rfl⟩
    exact Bool.noConfusion (congrArg Prod.fst eq)

/-- Choose k distinct vectors with the same Boolean value, with actual
Fin-indexed witnesses and no arbitrary finite-type or decidability hypotheses. -/
theorem majority_embedding (n k : Nat) (hsize : 2*k≤2^n) (f : Cube n → Bool) :
    ∃b : Bool, ∃p : Fin k → Cube n, Function.Injective p ∧ ∀i, f (p i)=b := by
  have pt (x : Cube n) : (if f x=false then (1:Int) else 0)+(if f x=true then 1 else 0)=1 := by cases f x <;> rfl
  have eq:=congrArg (total n) (funext pt)
  rw [sum_add,total_one] at eq
  change count n f false+count n f true=(2:Int)^n at eq
  have room : (2:Int)*(k:Int)≤(2:Int)^n:=Int.ofNat_le.mpr hsize
  have large : ∃b : Bool, (k:Int)≤count n f b := by
    by_cases h : (k:Int)≤count n f false
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  obtain ⟨b,hb⟩:=large
  let l:=marked n f b
  have len : k≤l.length := by have h:=marked_length n f b; change (l.length:Int)=_ at h; omega
  let ix (i : Fin k) : i.val<l.length:=Nat.lt_of_lt_of_le i.isLt len
  let p (i : Fin k) := l[i.val]'(ix i)
  refine ⟨b,p,?_,?_⟩
  · intro i j eq
    have v : i.val=j.val := (List.getElem_inj (h₀:=ix i) (h₁:=ix j) (marked_nodup n f b)).1 eq
    exact Fin.eq_of_val_eq v
  · intro i
    exact (mem_marked n f b (p i)).1 (List.getElem_mem (h:=ix i))

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.marked_nodup
#print axioms Erdos77SwitchRigidity.majority_embedding
