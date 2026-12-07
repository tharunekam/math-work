module
public import RedMask
public section
namespace Erdos132.RedMask
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.FiveColourRejection

@[expose] def encode : (n : Nat)→(Fin n→Fin 5)→Nat
  | 0,_ => 0
  | n+1,r => (r 0).val+5*encode n (fun i => r i.succ)

@[expose] def digit5 (r k : Nat) : Fin 5 := ⟨(r/5^k)%5,Nat.mod_lt _ (by decide)⟩

theorem digit_encode (n : Nat) (r : Fin n→Fin 5) (i : Fin n) :
    digit5 (encode n r) i.val=r i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · apply Fin.ext
      simp only [digit5,encode,Fin.val_zero,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (r 0).isLt]
    · have step := ih (fun i => r i.succ) j
      apply Fin.ext
      have div5 : ((r 0).val+5*encode n (fun i => r i.succ))/5=encode n (fun i => r i.succ) := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0<5),Nat.div_eq_of_lt (r 0).isLt]
        exact Nat.zero_add _
      simpa only [digit5,encode,Fin.val_succ,Nat.pow_succ,Nat.mul_comm (5^j.val) 5,←Nat.div_div_eq_div_mul,div5]
        using congrArg Fin.val step

@[expose] def lookup (s : Chart) (z v : Nat) : List Nat→Fin 5
  | [] => 0
  | a::rest => if (token s.frame a).val=v then hue s.frame (digit z a) else lookup s z v rest

theorem lookup_eq (s : Chart) (z v : Nat) (xs : List Nat) (c : Fin 5)
    (hit : ∃a∈xs,(token s.frame a).val=v)
    (same : ∀a∈xs,(token s.frame a).val=v → hue s.frame (digit z a)=c) :
    lookup s z v xs=c := by
  induction xs with
  | nil => obtain ⟨_,mem,_⟩ := hit; simp at mem
  | cons a rest ih =>
    by_cases first : (token s.frame a).val=v
    · simpa [lookup,first] using same a (by simp) first
    · have sub : ∃ b∈rest,(token s.frame b).val=v := by
        obtain ⟨b,used,value⟩ := hit
        rcases List.mem_cons.mp used with eq|mem
        · exact (first (eq ▸ value)).elim
        · exact ⟨b,mem,value⟩
      simpa [lookup,first] using ih sub (fun b mem eq => same b (List.mem_cons_of_mem _ mem) eq)

@[expose] def component (s : Chart) (m z : Nat) (v : Fin (s.frame.old+1)) : Fin 5 :=
  if outside s v.val then 4 else lookup s z v.val (List.range m)

@[expose] def reconstructed (s : Chart) (m z : Nat) : Nat :=
  encode (s.frame.old+1) (component s m z)

/-- Finite projection onto the preserved colours and exact restoration of
the deleted exceptional spokes. -/
theorem reconstruction (s : Chart) (j : Id) (good : Good s j)
    (r : Fin (s.frame.old+1)→Fin 5) (z : Nat)
    (mark : ∀v, outside s v.val=true ↔ r v=4)
    (retained : ∀a : Fin (sites j), r (token s.frame a.val)=hue s.frame (digit z a.val)) :
    encode (s.frame.old+1) r=reconstructed s (sites j) z := by
  have eq : r=component s (sites j) z := by
    funext v
    by_cases red : outside s v.val=true
    · simpa [component,red] using (mark v).mp red
    · have outsideFalse : outside s v.val=false := by cases e : outside s v.val <;> simp_all
      obtain ⟨a,hit⟩ := (good.2.2.2.2 v).mp outsideFalse
      have found : ∃i∈List.range (sites j),(token s.frame i).val=v.val :=
        ⟨a.val,List.mem_range.mpr a.isLt,congrArg Fin.val hit⟩
      have fixed : ∀i∈List.range (sites j),(token s.frame i).val=v.val → hue s.frame (digit z i)=r v := by
        intro i mem h
        let t : Fin (sites j) := ⟨i,List.mem_range.mp mem⟩
        have loc : token s.frame i=v := Fin.ext h
        exact (retained t).symm.trans (congrArg r loc)
      simpa [component,outsideFalse] using (lookup_eq s z v.val _ (r v) found fixed).symm
  exact congrArg (encode (s.frame.old+1)) eq

end Erdos132.RedMask
#print axioms Erdos132.RedMask.digit_encode
#print axioms Erdos132.RedMask.reconstruction
