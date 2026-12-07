module
prelude
public import ListTripleBridge
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.DeletionTransversal

def survive (es : List (List Nat)) (x : Nat) := es.filter (fun e => decide (x∉e))

def tree : Nat → List (List Nat) → Bool
  | _,[] => false
  | 0,_::_ => true
  | k+1,e::es => e.all (fun x => tree k (survive es x))

theorem extract (F : Nat → Prop) (k : Nat) (rows : List (List Nat))
    (hit : ∀e∈rows,∃x∈e,F x) (valid : tree k rows=true) :
    ∃ys : List Nat,ys.length=k+1 ∧ ys.Nodup ∧ ∀x∈ys,F x ∧ ∃e∈rows,x∈e := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => simp [tree] at valid
    | cons e es =>
      obtain ⟨x,hx,fx⟩ := hit e List.mem_cons_self
      refine ⟨[x],rfl,by simp,?_⟩
      intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact ⟨fx,e,List.mem_cons_self,hx⟩
  | succ k ih =>
    cases rows with
    | nil => simp [tree] at valid
    | cons e es =>
      obtain ⟨x,hx,fx⟩ := hit e List.mem_cons_self
      have pass := List.all_eq_true.mp valid x hx
      have child v (hv : v∈survive es x) := hit v (List.mem_cons_of_mem e (List.mem_filter.mp hv).1)
      obtain ⟨ys,sz,nd,supp⟩ := ih (survive es x) child pass
      have fresh : x∉ys := by
        intro hy
        obtain ⟨edge,inRows,inEdge⟩ := (supp x hy).2
        exact (of_decide_eq_true (List.mem_filter.mp inRows).2) inEdge
      refine ⟨x::ys,by simp [sz],List.nodup_cons.mpr ⟨fresh,nd⟩,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|rest
      · exact ⟨fx,e,List.mem_cons_self,hx⟩
      · obtain ⟨f,edge,inRows,inEdge⟩ := supp z rest
        exact ⟨f,edge,List.mem_cons_of_mem e (List.mem_filter.mp inRows).1,inEdge⟩

structure Obstruction where
  edge : List Nat
  u : List Nat
  v : List Nat
  tag : Nat

def Ready (x : Nat) (o : Obstruction) : Prop :=
  o.u.length=3 ∧ o.v.length=3 ∧ o.u.sum=o.v.sum ∧ o.u.count o.tag≠o.v.count o.tag ∧
    o.u.all (fun a => decide (a=0 ∨ a=x ∨ a∈o.edge))=true ∧
    o.v.all (fun a => decide (a=0 ∨ a=x ∨ a∈o.edge))=true

instance (x : Nat) (o : Obstruction) : Decidable (Ready x o) := by
  unfold Ready
  infer_instance

theorem obstructs {P : Nat → Prop} (b3 : ListTripleBridge.Unique P)
    (x : Nat) (o : Obstruction) (zero : P 0) (new : P x) (audit : Ready x o) : ∃a∈o.edge,¬P a := by
  apply Classical.byContradiction
  intro nope
  obtain ⟨lu,lv,sum,counts,u,v⟩ := audit
  have support (s : List Nat) (hs : s.all (fun a => decide (a=0 ∨ a=x ∨ a∈o.edge))=true) :
      ∀a∈s,P a := by
    intro a ha
    rcases of_decide_eq_true (List.all_eq_true.mp hs a ha) with e|e|h
    · simpa only [e] using zero
    · simpa only [e] using new
    · exact Classical.byContradiction (fun bad => nope ⟨a,h,bad⟩)
  have perm := b3 o.u o.v (support o.u u) (support o.v v) lu lv sum
  exact counts (perm.count_eq o.tag)

end Erdos41.DeletionTransversal
#print axioms Erdos41.DeletionTransversal.extract
#print axioms Erdos41.DeletionTransversal.obstructs
