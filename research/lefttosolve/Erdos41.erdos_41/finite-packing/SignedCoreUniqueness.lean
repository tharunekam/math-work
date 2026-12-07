module
prelude
public import ParetoGapCompression

@[expose] public section
namespace Erdos41.SignedCoreUniqueness
open ParetoGapCompression

private theorem weights (w : Nat → Int) (s t : List Nat) :
    weight w (s++t)=weight w s+weight w t := by
  induction s with
  | nil => simp [weight]
  | cons i s ih => simp only [List.cons_append,weight,ih]; omega

private theorem counts (b : Nat → Bool) (s t : List Nat) :
    count b (s++t)=count b s+count b t := by
  induction s with
  | nil => simp [count]
  | cons i s ih => simp only [List.cons_append,count,ih]; omega

private def restrictTo (b : Nat → Bool) (s : List Nat) (i : Nat) : Bool :=
  if i∈s then b i else false

private theorem same_counts (a b : Nat → Bool) (s : List Nat)
    (same : ∀i∈s,a i=b i) : count a s=count b s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have t := ih (fun j hj => same j (List.mem_cons_of_mem _ hj))
    simp only [count,same i List.mem_cons_self,t]

private theorem smaller (b : Nat → Bool) (s t : List Nat) :
    count (restrictTo b s) t≤count b t := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    by_cases hit : i∈s
    · simp only [count,restrictTo,if_pos hit]; omega
    · cases hb : b i <;> simp [count,restrictTo,hit,hb] <;> omega

private theorem none (s : List Nat) : count (fun _ => false) s=0 := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [count,ih]

private theorem positive (u v x y : List Nat) (disjoint : ∀i∈v,i∉u)
    (both : BagEq (u++y) (x++v)) (b : Nat → Bool) : count b u≤count b x := by
  let q := restrictTo b u
  have a : count q u=count b u := same_counts _ _ _ (fun i hi => by simp [q,restrictTo,hi])
  have c : count q v=0 := (same_counts q (fun _ => false) v
      (fun i hi => by simp [q,restrictTo,disjoint i hi])).trans (none v)
  have e := both q
  simp only [counts,a,c,Nat.add_zero] at e
  have le := smaller b u x
  change count q x≤count b x at le
  omega

/-- At permissible total order, two reduced signed representations of
one integer discrepancy must have the same positive and negative
multisets. Their lengths on each side may initially differ. -/
theorem signed_unique (P : Nat → Prop) (w : Nat → Int) (H : Nat) (old : UniqueUpTo P w H)
    (u v x y : List Nat) (pu : ∀i∈u,P i) (pv : ∀i∈v,P i)
    (px : ∀i∈x,P i) (py : ∀i∈y,P i)
    (dis1 : ∀i∈v,i∉u) (dis2 : ∀i∈y,i∉x)
    (len : u.length+y.length=x.length+v.length) (cap : u.length+y.length≤H)
    (eq : weight w u-weight w v=weight w x-weight w y) :
    BagEq u x ∧ BagEq v y := by
  have both : BagEq (u++y) (x++v) := by
    apply old
    · intro i hi; exact (List.mem_append.mp hi).elim (pu i) (py i)
    · intro i hi; exact (List.mem_append.mp hi).elim (px i) (pv i)
    · simpa only [List.length_append] using len
    · simpa only [List.length_append] using cap
    · rw [weights,weights]; omega
  have pos : BagEq u x := fun b => Nat.le_antisymm (positive u v x y dis1 both b)
      (positive x y u v dis2 (fun z => (both z).symm) b)
  refine ⟨pos,?_⟩
  intro b
  have e := both b
  simp only [counts,pos b] at e
  omega

end Erdos41.SignedCoreUniqueness
#print axioms Erdos41.SignedCoreUniqueness.signed_unique

