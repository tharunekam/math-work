import RegularOrders

/-! Simultaneous edge replacements at two possibly overlapping families of old vertices. -/
namespace Ramsey552.ApexDegree

open Ramsey552.EdgePentagons Ramsey552.RegularOrders

variable {V J : Type} {k : Nat}

def Cut (P Q : J × Fin k → V) (x y : V) : Prop :=
  ∃ a, P a = x ∧ Q a = y

def Joined (Q : J × Fin k → V) (M : J × Fin k → J × Fin k) (x y : V) : Prop :=
  ∃ a, Q a = x ∧ Q (M a) = y

def Adj (g : Graph V) (P Q : J × Fin k → V) (M : J × Fin k → J × Fin k) :
    Sum V J → Sum V J → Prop
  | .inl x, .inl y => (g.adj x y ∧ ¬ Cut P Q x y ∧ ¬ Cut P Q y x) ∨ Joined Q M x y
  | .inl x, .inr j => ∃ i, P (j,i) = x
  | .inr j, .inl x => ∃ i, P (j,i) = x
  | .inr _, .inr _ => False

/-- At a fixed old vertex, relate each former neighbor to the neighbor replacing it. -/
private def Replaces (g : Graph V) (P Q : J × Fin k → V) (M : J × Fin k → J × Fin k)
    (x y : V) (z : Sum V J) : Prop :=
  (g.adj x y ∧ ¬ Cut P Q x y ∧ ¬ Cut P Q y x ∧ z = .inl y) ∨
  (∃ a, P a = x ∧ Q a = y ∧ z = .inr a.1) ∨
  (∃ a, Q a = x ∧ P a = y ∧ z = .inl (Q (M a)))

private theorem total {g : Graph V} {P Q : J × Fin k → V} {M} {x y : V}
    (edge : g.adj x y) : ∃ z, Replaces g P Q M x y z := by
  classical
  by_cases forward : Cut P Q x y
  · obtain ⟨a,hp,hq⟩ := forward
    exact ⟨_,Or.inr (Or.inl ⟨a,hp,hq,rfl⟩)⟩
  by_cases backward : Cut P Q y x
  · obtain ⟨a,hp,hq⟩ := backward
    exact ⟨_,Or.inr (Or.inr ⟨a,hq,hp,rfl⟩)⟩
  exact ⟨_,Or.inl ⟨edge,forward,backward,rfl⟩⟩

private theorem oldEdge {g : Graph V} {P Q : J × Fin k → V} {M}
    (old : ∀ a, g.adj (P a) (Q a)) {x y z} (h : Replaces g P Q M x y z) : g.adj x y := by
  rcases h with ⟨e,_,_,_⟩ | ⟨a,rfl,rfl,_⟩ | ⟨a,rfl,rfl,_⟩
  · exact e
  · exact old a
  · exact g.symm (old a)

private theorem noBoth {P Q : J × Fin k → V}
    (noBack : ∀ a b, P a = Q b → Q a ≠ P b) {x y : V}
    (h : Cut P Q x y) (h' : Cut P Q y x) : False := by
  obtain ⟨a,hp,hq⟩ := h
  obtain ⟨b,hp',hq'⟩ := h'
  exact noBack a b (hp.trans hq'.symm) (hq.trans hp'.symm)

private theorem uniqueNew {g : Graph V} {P Q : J × Fin k → V} {M}
    (pInj : ∀ a b, P a = P b → a = b) (qInj : ∀ a b, Q a = Q b → a = b)
    (noBack : ∀ a b, P a = Q b → Q a ≠ P b)
    {x y z w} (hz : Replaces g P Q M x y z) (hw : Replaces g P Q M x y w) : z = w := by
  rcases hz with ⟨_,nf,nr,rfl⟩ | ⟨a,pa,qa,rfl⟩ | ⟨a,qa,pa,rfl⟩
  · rcases hw with ⟨_,_,_,rfl⟩ | ⟨b,pb,qb,_⟩ | ⟨b,qb,pb,_⟩
    · rfl
    · exact (nf ⟨b,pb,qb⟩).elim
    · exact (nr ⟨b,pb,qb⟩).elim
  · rcases hw with ⟨_,nf,_,_⟩ | ⟨b,pb,qb,rfl⟩ | ⟨b,qb,pb,_⟩
    · exact (nf ⟨a,pa,qa⟩).elim
    · rw [pInj a b (pa.trans pb.symm)]
    · exact (noBoth noBack ⟨a,pa,qa⟩ ⟨b,pb,qb⟩).elim
  · rcases hw with ⟨_,_,nr,_⟩ | ⟨b,pb,qb,_⟩ | ⟨b,qb,pb,rfl⟩
    · exact (nr ⟨a,pa,qa⟩).elim
    · exact (noBoth noBack ⟨b,pb,qb⟩ ⟨a,pa,qa⟩).elim
    · rw [qInj a b (qa.trans qb.symm)]

private theorem uniqueOld {g : Graph V} {P Q : J × Fin k → V} {M}
    (pInj : ∀ a b, P a = P b → a = b) (qInj : ∀ a b, Q a = Q b → a = b)
    (fresh : ∀ a, ¬g.adj (Q a) (Q (M a)))
    {x y v z} (hy : Replaces g P Q M x y z) (hv : Replaces g P Q M x v z) : y = v := by
  rcases hy with ⟨edge,_,_,rfl⟩ | ⟨a,pa,qa,rfl⟩ | ⟨a,qa,pa,rfl⟩
  · rcases hv with ⟨_,_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨b,qb,_,eq⟩
    · exact Sum.inl.inj eq
    · cases eq
    · obtain rfl := Sum.inl.inj eq
      exact (fresh b (qb ▸ edge)).elim
  · rcases hv with ⟨_,_,_,eq⟩ | ⟨b,pb,qb,_⟩ | ⟨_,_,_,eq⟩
    · cases eq
    · obtain rfl := pInj a b (pa.trans pb.symm)
      exact qa.symm.trans qb
    · cases eq
  · rcases hv with ⟨edge,_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨b,qb,pb,_⟩
    · obtain rfl := Sum.inl.inj eq
      exact (fresh a (qa ▸ edge)).elim
    · cases eq
    · obtain rfl := qInj a b (qa.trans qb.symm)
      exact pa.symm.trans pb

private theorem newEdge {g : Graph V} {P Q : J × Fin k → V} {M} (x : V) (z : Sum V J) :
    Adj g P Q M (.inl x) z ↔ ∃ y, Replaces g P Q M x y z := by
  cases z with
  | inl w =>
    constructor
    · rintro (⟨hw,nf,nr⟩ | ⟨a,hq,hw⟩)
      · exact ⟨w,Or.inl ⟨hw,nf,nr,rfl⟩⟩
      · exact ⟨P a,Or.inr (Or.inr ⟨a,hq,rfl,congrArg Sum.inl hw.symm⟩)⟩
    · rintro ⟨y,⟨hw,nf,nr,e⟩ | ⟨_,_,_,e⟩ | ⟨a,hq,_,e⟩⟩
      · obtain rfl := Sum.inl.inj e
        exact Or.inl ⟨hw,nf,nr⟩
      · cases e
      · exact Or.inr ⟨a,hq,(Sum.inl.inj e).symm⟩
  | inr j =>
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨Q (j,i),Or.inr (Or.inl ⟨(j,i),hi,rfl,rfl⟩)⟩
    · rintro ⟨y,⟨_,_,_,e⟩ | ⟨⟨u,i⟩,hp,_,e⟩ | ⟨_,_,_,e⟩⟩
      · cases e
      · obtain rfl := Sum.inr.inj e
        exact ⟨i,hp⟩
      · cases e

theorem degree (g : Graph V) (P Q : J × Fin k → V) (M : J × Fin k → J × Fin k)
    (hg : Degree g k) (pInj : ∀ a b, P a = P b → a = b)
    (qInj : ∀ a b, Q a = Q b → a = b) (old : ∀ a, g.adj (P a) (Q a))
    (fresh : ∀ a, ¬g.adj (Q a) (Q (M a))) (noBack : ∀ a b, P a = Q b → Q a ≠ P b)
    (out : Graph (Sum V J)) (ha : ∀ x y, out.adj x y ↔ Adj g P Q M x y) : Degree out k := by
  classical
  intro x
  cases x with
  | inr j =>
    refine ⟨fun i => Sum.inl (P (j,i)),fun i i' eq =>
      congrArg Prod.snd (pInj _ _ (Sum.inl.inj eq)),?_⟩
    intro z; rw [ha]
    cases z <;> simp [Adj]
  | inl x =>
    obtain ⟨f,inj,onto⟩ := hg x
    have existsNew (i : Fin k) : ∃ z, Replaces g P Q M x (f i) z :=
      total ((onto (f i)).mpr ⟨i,rfl⟩)
    let target (i : Fin k) := Classical.choose (existsNew i)
    have route (i : Fin k) : Replaces g P Q M x (f i) (target i) := Classical.choose_spec _
    refine ⟨target,?_,?_⟩
    · intro i j e
      exact inj i j (uniqueOld pInj qInj fresh (e ▸ route i) (route j))
    · intro z; rw [ha,newEdge]
      constructor
      · rintro ⟨y,hy⟩
        obtain ⟨i,rfl⟩ := (onto y).mp (oldEdge old hy)
        exact ⟨i,uniqueNew pInj qInj noBack (route i) hy⟩
      · rintro ⟨i,rfl⟩
        exact ⟨f i,route i⟩

#print axioms degree

end Ramsey552.ApexDegree
