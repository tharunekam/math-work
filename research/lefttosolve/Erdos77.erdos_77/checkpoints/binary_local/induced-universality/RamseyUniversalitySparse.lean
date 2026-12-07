prelude
import RamseyUniversalityProduct

namespace Erdos77Universality

/-- Keep just the vertices of B incident in color c to each member of L. -/
def common {V : Type} (R : V → V → Bool) (c : Bool) : List V → List V → List V
  | [], B => B
  | x::xs, B => common R c xs (B.filter (fun y => R x y == c))

theorem common_sublist {V : Type} (R : V → V → Bool) (c) (L B : List V) :
    (common R c L B).Sublist B := by
  induction L generalizing B with
  | nil => exact List.Sublist.refl _
  | cons x L ih => exact (ih _).trans List.filter_sublist

theorem common_edges {V : Type} (R : V → V → Bool) (c) (L B : List V) :
    ∀ x∈L, ∀ y∈common R c L B, R x y=c := by
  induction L generalizing B with
  | nil => simp
  | cons v L ih =>
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | ht
    · exact beq_iff_eq.mp (List.mem_filter.mp ((common_sublist R c L _).subset hy)).2
    · exact ih _ x ht y hy

private theorem split_count {V : Type} (p : V → Bool) (B : List V) :
    (B.filter p).length+(B.filter (fun y => !(p y))).length=B.length := by
  induction B with
  | nil => rfl
  | cons a B ih => cases h:p a <;> simp [List.filter,h] <;> omega

/-- Each pinned vertex removes at most t candidates in the opposite color. -/
theorem common_length {V : Type} (R : V → V → Bool) (c) (L B : List V) (t : Nat)
    (h : ∀ x∈L, (B.filter (fun y => !(R x y == c))).length≤t) :
    B.length≤(common R c L B).length+L.length*t := by
  induction L generalizing B with
  | nil => simp [common]
  | cons x L ih =>
    let D := B.filter (fun y => R x y == c)
    have sub : D.Sublist B := List.filter_sublist
    have rem := split_count (fun y => R x y == c) B
    have first := h x (List.mem_cons_self (l:=L))
    have rest : ∀ a∈L, (D.filter (fun y => !(R a y == c))).length≤t := by
      intro a ha
      exact Nat.le_trans ((sub.filter _).length_le) (h a (List.mem_cons_of_mem _ ha))
    have bound := ih D rest
    change D.length+_=B.length at rem
    change B.length≤(common R c L D).length+(L.length+1)*t
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- A sparse pair yields the full hereditary splitting witness. A set of at most
k vertices loses at most k*t of the second bucket, while every remaining pair
has the specified color. -/
theorem fork_of_sparse {V : Type} (R : V → V → Bool) (c) (T A B : List V) (k m t : Nat)
    (au : A.Nodup) (bu : B.Nodup) (asub : A⊆T) (bsub : B⊆T)
    (dis : ∀ x∈A, ∀ y∈B, x≠y) (ha : m≤A.length) (hb : m+k*t≤B.length)
    (bad : ∀ x∈A, (B.filter (fun y => !(R x y == c))).length≤t) : Fork R k m T := by
  refine ⟨c,A,au,asub,ha,?_⟩
  intro L hl size
  have sub := common_sublist R c L B
  have remain := common_length R c L B t (fun x hx => bad x (hl.supported hx))
  have lost := Nat.mul_le_mul_right t size
  refine ⟨common R c L B,sub.nodup bu,fun _ h => bsub (sub.subset h),by omega,?_⟩
  intro x hx y hy
  exact ⟨dis x (hl.supported hx) y (sub.subset hy),common_edges R c L B x hx y hy⟩

end Erdos77Universality
#print axioms Erdos77Universality.common_sublist
#print axioms Erdos77Universality.common_edges
#print axioms Erdos77Universality.common_length
#print axioms Erdos77Universality.fork_of_sparse
