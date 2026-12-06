module
prelude
public import PairWindowBudget
public import Init.ByCases

@[expose] public section
namespace Erdos41.PositiveDiagonalTickets
open CubicWindowPacking

/-- The signed label has two equal positive summands. The negative summand
may equal either positive summand. -/
def Diagonal (P : Nat → Prop) (label : Int) : Prop :=
  ∃ a c, P a ∧ P c ∧ label=(a:Int)+a-c

private theorem supported {P : Nat → Prop} {x y z : Nat} (hx : P x) (hy : P y)
    (hz : P z) : ∀ t∈[x,y,z], P t := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

/-- Every middle-negative label lies between the outer sites and avoids
every global diagonal signed representation. -/
theorem middle_hole {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) (ab : a<b) (bc : b<c) :
    (a:Int)≤(a:Int)+c-b ∧ (a:Int)+c-b≤(c:Int) ∧ ¬Diagonal P ((a:Int)+c-b) := by
  refine ⟨by omega,by omega,?_⟩
  rintro ⟨d,e,hd,he,eqn⟩
  have perm : ([e,a,c] : List Nat).Perm [b,d,d] :=
    uniq _ _ (supported he ha hc) (supported hb hd hd) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have mem := perm.mem_iff.mpr (show b∈[b,d,d] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have be : b=e := by omega
  subst e
  have pa := perm.cons_inv.mem_iff.mp (show a∈[a,c] from .head _)
  have pc := perm.cons_inv.mem_iff.mp (show c∈[a,c] from .tail _ (.head _))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pa pc
  omega

private def cart {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x::xs, ys => (ys.map (fun y=>(x,y))) ++ cart xs ys

private theorem cart_parts {α β : Type} {xs : List α} {ys : List β} {p : α×β}
    (hp : p∈cart xs ys) : p.1∈xs ∧ p.2∈ys := by
  induction xs with
  | nil => simp [cart] at hp
  | cons x xs ih =>
    rcases List.mem_append.mp hp with front | rest
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp front
      exact ⟨.head _,hy⟩
    · have both := ih rest
      exact ⟨.tail _ both.1,both.2⟩

private theorem cart_size {α β : Type} (xs : List α) (ys : List β) :
    (cart xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [cart]
  | cons x xs ih =>
    simp only [cart,List.length_append,List.length_map,List.length_cons,ih,Nat.succ_mul]
    omega

private theorem cart_distinct {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (cart xs ys).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp hx
    apply List.nodup_append.mpr
    refine ⟨?_,ih rest,?_⟩
    · apply List.pairwise_map.mpr
      exact hy.imp (fun h eqn => h (congrArg Prod.snd eqn))
    · intro a ha b hb same
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      have h := (cart_parts hb).1
      have e : x = b.1 := congrArg Prod.fst same
      apply absent
      rw [e]
      exact h

private def ticket (v : Nat×Nat×Nat) : Row := ⟨v.1,v.2.2,v.2.1⟩

private theorem ticket_inj {u v : Nat×Nat×Nat} (h : ticket u=ticket v) : u=v := by
  apply Prod.ext
  · exact congrArg Row.x h
  · apply Prod.ext
    · exact congrArg Row.z h
    · exact congrArg Row.y h

/-- Three ordered disjoint pools consume the product of their sizes in
different positive-interval holes, regardless of vertices beyond H. -/
theorem three_pool_bound {P : Nat → Prop} (uniq : ListTripleBridge.Unique P)
    (left mid right : List Nat) (dl : left.Nodup) (dm : mid.Nodup) (dr : right.Nodup)
    (ol : ∀ x∈left, P x) (om : ∀ x∈mid, P x) (orr : ∀ x∈right, P x)
    (lm : ∀ x∈left, ∀ y∈mid, x<y) (mr : ∀ y∈mid, ∀ z∈right, y<z)
    (H : Nat) (bound : ∀ z∈right, z≤H) (holes : List Int)
    (covers : ∀ w, 0≤w → w≤(H:Int) → ¬Diagonal P w → w∈holes) :
    left.length*(mid.length*right.length)≤holes.length := by
  let rows := cart left (cart mid right)
  have distinct : rows.Nodup := cart_distinct dl (cart_distinct dm dr)
  have parts (v : Nat×Nat×Nat) (hv : v∈rows) :
      v.1∈left ∧ v.2.1∈mid ∧ v.2.2∈right := by
    have outer := cart_parts hv
    have inner := cart_parts outer.2
    exact ⟨outer.1,inner.1,inner.2⟩
  have legal (v : Nat×Nat×Nat) (hv : v∈rows) : PairWindowBudget.Valid P (ticket v) := by
    obtain ⟨hl,hm,hr⟩ := parts v hv
    have h₁ := lm _ hl _ hm
    have h₂ := mr _ hm _ hr
    change P v.1 ∧ P v.2.2 ∧ P v.2.1 ∧ v.1 ≤ v.2.2 ∧ v.2.1 ≠ v.1 ∧ v.2.1 ≠ v.2.2
    exact ⟨ol _ hl,orr _ hr,om _ hm,by omega,by omega,by omega⟩
  let label (v : Nat×Nat×Nat) := (ticket v).signedValue
  have uniqueLabels : (rows.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro u v hu hv ne same
    exact ne (ticket_inj (PairWindowBudget.injective P uniq _ _ (legal u hu) (legal v hv) same))
  have contained : rows.map label ⊆ holes := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hl,hm,hr⟩ := parts v hv
    have h := middle_hole uniq (ol _ hl) (om _ hm) (orr _ hr) (lm _ hl _ hm) (mr _ hm _ hr)
    have top := bound _ hr
    change ((v.1:Int)+v.2.2-v.2.1)∈holes
    exact covers _ (by omega) (by omega) h.2.2
  simpa only [List.length_map,rows,cart_size] using uniqueLabels.length_le_of_subset contained

end Erdos41.PositiveDiagonalTickets
#print axioms Erdos41.PositiveDiagonalTickets.middle_hole
#print axioms Erdos41.PositiveDiagonalTickets.three_pool_bound
