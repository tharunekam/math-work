module
prelude
public import CanonicalDeletionPersistence
public import CollisionFreeInsertion
public import Init.Classical

@[expose] public section
namespace Erdos41.CanonicalFutureWitness
open PrefixTransplant

private theorem indexed (a : Nat → Nat) (removed ys : List Nat)
    (sup : ∀ z∈ys,∃ i,i∉removed ∧ a i=z) :
    ∃ js : List Nat, js.map a=ys ∧ ∀ j∈js,j∉removed := by
  induction ys with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons z ys ih =>
    obtain ⟨j,kept,eq⟩ := sup z List.mem_cons_self
    obtain ⟨js,rep,rest⟩ := ih (fun w hw => sup w (List.mem_cons_of_mem z hw))
    refine ⟨j::js,by simp only [List.map_cons,eq,rep],?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|tail
    · exact kept
    · exact rest k tail

/-- One witness uses at most five old slots. The list e remembers just their
indices on or after the skipped site's insertion rank i. -/
def Witness (a : Nat → Nat) (i x : Nat) (e : List Nat) : Prop :=
  ∃ (k : Nat) (u v : List Nat), 0<k ∧ k+u.length=3 ∧ v.length=3 ∧
    k*x+(u.map a).sum=(v.map a).sum ∧
    e=(u++v).filter (fun j => decide (i≤j))

theorem after_deletion (a : Nat → Nat) (i x : Nat) (removed : List Nat)
    (uniq : B3 (fun z => ∃j,a j=z))
    (failure : ¬B3 (fun z => z=x ∨ ∃j,j∉removed ∧ a j=z))
    (earlierOnly : CollisionFreeInsertion.Separated (fun z => ∃j,j<i ∧ a j=z) x) :
    ∃ e : List Nat, Witness a i x e ∧ e≠[] ∧ e.length≤5 ∧
      (∀j∈e,i≤j) ∧ (∀j∈e,j∉removed) := by
  let P := fun z => ∃ j,j∉removed ∧ a j=z
  have small : B3 P := by
    intro u v su sv lu lv eq
    have sub (z : Nat) (hz : P z) : ∃j,a j=z := by
      obtain ⟨j,_,h⟩ := hz
      exact ⟨j,h⟩
    exact uniq u v (fun z hz => sub z (su z hz)) (fun z hz => sub z (sv z hz)) lu lv eq
  let j0 := CanonicalDeletionPersistence.skip 0 removed 0
  have kept : P (a j0) := ⟨j0,CanonicalDeletionPersistence.avoid 0 removed 0,rfl⟩
  have conflict : ∃ (k : Nat) (l r : List Nat), 0<k ∧ k+l.length=3 ∧ r.length=3 ∧
      Supported P l ∧ Supported P r ∧ k*x+l.sum=r.sum := by
    apply Classical.byContradiction
    intro none
    apply failure
    apply CollisionFreeInsertion.b3_insert small kept
    intro k u v hk hu hv su sv eq
    exact none ⟨k,u,v,hk,hu,hv,su,sv,eq⟩
  obtain ⟨k,l,r,hk,hl,hr,sl,sr,eq⟩ := conflict
  obtain ⟨u,um,uk⟩ := indexed a removed l sl
  obtain ⟨v,vm,vk⟩ := indexed a removed r sr
  have ul : u.length=l.length := by simpa only [List.length_map] using congrArg List.length um
  have vl : v.length=r.length := by simpa only [List.length_map] using congrArg List.length vm
  let e := (u++v).filter (fun j => decide (i≤j))
  have tag (j : Nat) (hj : j∈e) := List.mem_filter.mp hj
  refine ⟨e,⟨k,u,v,hk,by omega,by omega,by rw [um,vm]; exact eq,rfl⟩,?_,?_,?_,?_⟩
  · intro empty
    have early (j : Nat) (hj : j∈u++v) : j<i := by
      by_cases before : j<i
      · exact before
      · have he : j∈e := List.mem_filter.mpr ⟨hj,decide_eq_true (by omega)⟩
        rw [empty] at he
        exact False.elim (List.not_mem_nil he)
    apply earlierOnly k l r hk hl hr _ _ eq
    · intro z hz
      rw [←um] at hz
      obtain ⟨j,hj,rep⟩ := List.mem_map.mp hz
      exact ⟨j,early j (List.mem_append.mpr (Or.inl hj)),rep⟩
    · intro z hz
      rw [←vm] at hz
      obtain ⟨j,hj,rep⟩ := List.mem_map.mp hz
      exact ⟨j,early j (List.mem_append.mpr (Or.inr hj)),rep⟩
  · have h : e.length≤(u++v).length := List.length_filter_le _ _
    simp only [List.length_append] at h
    omega
  · exact fun j hj => of_decide_eq_true (tag j hj).2
  · intro j hj
    exact (List.mem_append.mp (tag j hj).1).elim (uk j) (vk j)

end Erdos41.CanonicalFutureWitness
#print axioms Erdos41.CanonicalFutureWitness.after_deletion
