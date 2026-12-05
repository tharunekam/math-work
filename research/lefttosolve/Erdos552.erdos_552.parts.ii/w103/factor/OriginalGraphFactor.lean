import MateProjection

namespace Ramsey552.OriginalGraphFactor
open Ramsey552.RestoreCases Ramsey552.FiniteRestore Ramsey552.CanonicalCount Ramsey552.TerminalCounting
open Ramsey552.GadgetCardinality Ramsey552.MateProjection Ramsey552.CountInvariance

variable {V P Q : Type} (G : Gadget V P Q)

/-- Each port represents an actual ordered edge of the host graph;
simplicity means a source/target pair determines the port. -/
structure Represents (E : V → V → Prop) where
  actual : ∀ p, E (G.atPort p) (G.atPort (G.opposite p))
  unique : ∀ p q, G.atPort p=G.atPort q →
    G.atPort (G.opposite p)=G.atPort (G.opposite q) → p=q

def factorEdge {ps : Enumeration P} {f : V → Nat} (F : OriginalFactor G ps f) (x y : V) : Prop :=
  ∃ p, F.selected p ∧ G.atPort p=x ∧ G.atPort (G.opposite p)=y

theorem factorSymmetric {ps : Enumeration P} {f : V → Nat} (F : OriginalFactor G ps f)
    (x y : V) (h : factorEdge G F x y) : factorEdge G F y x := by
  obtain ⟨p,sel,s,t⟩ := h
  exact ⟨G.opposite p,(F.symmetric p).mp sel,t,by simpa only [G.involution] using s⟩

theorem factorLoopless {ps : Enumeration P} {f : V → Nat} (F : OriginalFactor G ps f) (x : V) :
    ¬factorEdge G F x x := by
  rintro ⟨p,_,s,t⟩
  exact G.external p (t.trans s.symm)

theorem factorSubgraph {E : V → V → Prop} (R : Represents G E) {ps : Enumeration P}
    {f : V → Nat} (F : OriginalFactor G ps f) (x y : V) (h : factorEdge G F x y) : E x y := by
  obtain ⟨p,_,rfl,rfl⟩ := h
  exact R.actual p

/-- The degree is counted directly on original graph vertices and counts
each neighbor once. -/
theorem graphDegree {E : V → V → Prop} (R : Represents G E) (vs : Enumeration V)
    (ps : Enumeration P) {f : V → Nat} (F : OriginalFactor G ps f) (v : V) :
    num vs.elems (factorEdge G F v)=f v := by
  classical
  let keep := fun p => G.atPort p=v ∧ F.selected p
  let chosen := subtypeEnum ps keep
  let endpoint := fun p : {p // keep p} => G.atPort (G.opposite p.val)
  let w := fun u => if factorEdge G F v u then 1 else 0
  have inj (p q : {p // keep p}) (h : endpoint p=endpoint q) : p=q := by
    exact Subtype.ext (R.unique p.val q.val (p.property.1.trans q.property.1.symm) h)
  have support (u : V) (no : ¬∃p, endpoint p=u) : w u=0 := by
    have ne : ¬factorEdge G F v u := by
      rintro ⟨p,hp,atv,hq⟩
      exact no ⟨⟨p,atv,hp⟩,hq⟩
    simp [w,ne]
  have imageOne (p : {p // keep p}) : w (endpoint p)=1 := by
    have adj : factorEdge G F v (endpoint p) := ⟨p.val,p.property.2,p.property.1,rfl⟩
    simp [w,adj]
  change sumOn vs.elems w = _
  rw [sumImage chosen vs endpoint inj w support,sumCongr chosen.elems _ _ (fun p _ => imageOne p),ones]
  change (select keep ps.elems).length = _
  rw [selectLength]
  exact F.degree v

/-- Output of a perfect matching is a spanning, symmetric loopless edge
subrelation of the original host with precisely the prescribed degrees. -/
theorem subgraphFromMate [DecidableEq V] {E : V → V → Prop} (R : Represents G E)
    (vs : Enumeration V) (ps : Enumeration P) (qs : Enumeration Q) (f : V → Nat)
    (law : ∀ v, pop G.atDummy v qs.elems+f v=pop G.atPort v ps.elems)
    (mate : PerfectMate G) : ∃ H : V → V → Prop,
      (∀ x y, H x y → H y x) ∧ (∀ x, ¬H x x) ∧ (∀ x y, H x y → E x y) ∧
      ∀ x, num vs.elems (H x)=f x := by
  let F := fromPerfectMate G mate ps qs f law
  exact ⟨factorEdge G F,factorSymmetric G F,factorLoopless G F,factorSubgraph G R F,
    graphDegree G R vs ps F⟩

#print axioms graphDegree
#print axioms subgraphFromMate
end Ramsey552.OriginalGraphFactor
