import W868Draft.TwoClosedLinks
import W868Draft.ThreeLinkCover

/-! # An atlas of compatible closed neighbourhoods for the exact graph reduction. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace W868.ExactLinkAtlas
open SimpleGraph W868.RootedAtlas W868.TwoClosedLinks W868.TracePrecolouring

variable {I : Type*} [LinearOrder I]

abbrev root (p : Entry I) : I := p.val.root
def Reports (p : Entry I) (G : SimpleGraph I) : Prop := shape G (root p) = p.val

def Together (p q : Entry I) : Prop :=
  ∃ G : SimpleGraph I, G.CliqueFree 4 ∧ Reports p G ∧ Reports q G ∧ G.Adj (root p) (root q)

private theorem flip {p q : Entry I} (h : Together p q) : Together q p := by
  obtain ⟨G,f,a,b,e⟩ := h
  exact ⟨G,f,b,a,e.symm⟩

private theorem different {p q : Entry I} (h : Together p q) : root p ≠ root q := by
  obtain ⟨_,_,_,_,e⟩ := h
  exact e.ne

def exactHost (I : Type*) [LinearOrder I] : SimpleGraph (Entry I) where
  Adj := Together
  symm := ⟨fun _ _ h => flip h⟩
  loopless := ⟨fun _ h => different h rfl⟩

private theorem recorded_dom {p : Entry I} {G : SimpleGraph I} (h : Reports p G) :
    p.val.dom = leftDom G (root p) := (congrArg Chart.dom h).symm

private theorem recorded_table {p : Entry I} {G : SimpleGraph I} (h : Reports p G) :
    p.val.G = mask G p.val.dom := by
  rw [recorded_dom h]
  exact (congrArg Chart.G h).symm

private theorem observed {p : Entry I} {G : SimpleGraph I} (h : Reports p G) {x y : I} :
    p.val.G.Adj x y ↔ x ∈ p.val.dom ∧ y ∈ p.val.dom ∧ G.Adj x y :=
  Iff.of_eq (congrArg (fun H : SimpleGraph I => H.Adj x y) (recorded_table h))

private theorem domain_le {p : Entry I} {G : SimpleGraph I} (h : Reports p G) {x : I}
    (mem : x ∈ p.val.dom) : x ≤ root p := by
  rw [recorded_dom h] at mem
  exact mem.elim (fun e => e.le) (fun e => e.1.le)

private theorem sees {p q : Entry I} (h : Together p q) (lt : root p < root q) :
    root p ∈ q.val.dom ∧ q.val.G.Adj (root p) (root q) := by
  obtain ⟨G,_,_,b,edge⟩ := h
  have mem : root p ∈ q.val.dom := by rw [recorded_dom b]; exact Or.inr ⟨lt,edge⟩
  exact ⟨mem,(observed b).2 ⟨mem,q.val.own,edge⟩⟩

private theorem inside_root {p : Entry I} {G : SimpleGraph I} (h : Reports p G) {x : I}
    (mem : x ∈ p.val.dom) (ne : root p ≠ x) : p.val.G.Adj (root p) x := by
  apply (observed h).2
  refine ⟨p.val.own,mem,?_⟩
  rw [recorded_dom h] at mem
  exact (mem.resolve_left (Ne.symm ne)).2.symm

private theorem no_four {V : Type*} {G : SimpleGraph V} (free : G.CliqueFree 4)
    (f : Fin 4 → V) (e : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : False := by
  apply (not_cliqueFree_iff_top_isContained 4).mpr _ free
  exact ⟨⟨⟨f,fun h => e _ _ h⟩,fun _ _ eq => not_not.mp (fun n => (e _ _ n).ne eq)⟩⟩

private theorem no_four_vertices {V : Type*} {G : SimpleGraph V} (free : G.CliqueFree 4)
    {a b c d : V} (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  apply no_four free ![a,b,c,d]
  intro i j ne
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim | exact ab | exact ac | exact ad | exact bc | exact bd | exact cd
    | exact ab.symm | exact ac.symm | exact ad.symm | exact bc.symm | exact bd.symm | exact cd.symm

/-- Glue the three actual masked tables, changing no reported domain or edge.
No data outside those tables enters the constructed play. -/
theorem merge_ordered (p : Fin 3 → Entry I)
    (pairs : ∀ i j, i ≠ j → Together (p i) (p j))
    (o01 : root (p 0) < root (p 1)) (o12 : root (p 1) < root (p 2)) :
    ∃ U : SimpleGraph I, U.CliqueFree 4 ∧
      (∀ i, Reports (p i) U) ∧
      (∀ i j, i ≠ j → U.Adj (root (p i)) (root (p j))) := by
  classical
  let U : SimpleGraph I := {
    Adj := fun x y => ∃ i, (p i).val.G.Adj x y
    symm := ⟨fun _ _ ⟨i,e⟩ => ⟨i,e.symm⟩⟩
    loopless := ⟨fun _ ⟨_,e⟩ => e.ne rfl⟩ }
  have real (i : Fin 3) : ∃ G, Reports (p i) G := by
    obtain ⟨j,d⟩ := exists_ne i
    obtain ⟨G,_,h,_,_⟩ := pairs i j (Ne.symm d)
    exact ⟨G,h⟩
  have co (i j : Fin 3) : ∃ G, Reports (p i) G ∧ Reports (p j) G := by
    by_cases eq : i = j
    · subst j
      obtain ⟨G,h⟩ := real i
      exact ⟨G,h,h⟩
    · obtain ⟨G,_,a,b,_⟩ := pairs i j eq
      exact ⟨G,a,b⟩
  have within (i : Fin 3) {x y : I} (a : x ∈ (p i).val.dom) (b : y ∈ (p i).val.dom)
      (edge : U.Adj x y) : (p i).val.G.Adj x y := by
    obtain ⟨j,e⟩ := edge
    obtain ⟨G,hi,hj⟩ := co i j
    exact (observed hi).2 ⟨a,b,((observed hj).1 e).2.2⟩
  have sub (i : Fin 3) : mask U (p i).val.dom = (p i).val.G := by
    ext x y
    constructor
    · intro e
      exact within i e.1 e.2.1 e.2.2
    · intro e
      obtain ⟨G,hi⟩ := real i
      have m := (observed hi).1 e
      exact ⟨m.1,m.2.1,i,e⟩
  have dom (i : Fin 3) : leftDom U (root (p i)) = (p i).val.dom := by
    ext a
    constructor
    · rintro (eq | ⟨lt,j,e⟩)
      · exact eq.symm ▸ (p i).val.own
      · obtain ⟨G,hi,hj⟩ := co i j
        rw [recorded_dom hi]
        exact Or.inr ⟨lt,((observed hj).1 e).2.2⟩
    · intro m
      obtain ⟨G,hi⟩ := real i
      by_cases eq : a = root (p i)
      · exact Or.inl eq
      have lt := lt_of_le_of_ne (domain_le hi m) eq
      exact Or.inr ⟨lt,i,(inside_root hi m (Ne.symm eq)).symm⟩
  have kept (i : Fin 3) : Reports (p i) U := by
    obtain ⟨G,hi⟩ := real i
    change shape U (root (p i)) = (p i).val
    calc
      _ = shape G (root (p i)) := by simp only [shape,dom,← recorded_dom hi,sub,← recorded_table hi]
      _ = _ := hi
  have re (i j : Fin 3) (neq : i ≠ j) : U.Adj (root (p i)) (root (p j)) := by
    have h := pairs i j neq
    rcases lt_or_gt_of_ne (different h) with lt|lt
    · exact ⟨j,(sees h lt).2⟩
    · exact ⟨i,(sees (flip h) lt).2.symm⟩
  refine ⟨U,?_,kept,re⟩
  by_contra bad
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp bad
  have e (a b : Fin 4) (ne : a ≠ b) : U.Adj (f a) (f b) := f.toHom.map_rel ne
  let M (i : Fin 3) (a : Fin 4) := f a ∈ (p i).val.dom
  let R (i : Fin 3) (a : Fin 4) := root (p i) = f a
  apply W868.ThreeLinkCover.no_four_pattern M R
  · intro a b ne
    obtain ⟨i,edge⟩ := e a b ne
    obtain ⟨G,hi⟩ := real i
    have h := (observed hi).1 edge
    exact ⟨i,h.1,h.2.1⟩
  · intro i
    by_contra no
    have all (a : Fin 4) : M i a := Classical.byContradiction (fun miss => no ⟨a,miss⟩)
    exact no_four (p i).property f (fun a b ne => within i (all a) (all b) (e a b ne))
  · intro i none a b c ab ac bc ma mb mc
    obtain ⟨G,hi⟩ := real i
    exact no_four_vertices (p i).property (inside_root hi ma (none a))
      (inside_root hi mb (none b)) (inside_root hi mc (none c))
      (within i ma mb (e a b ab)) (within i ma mc (e a c ac)) (within i mb mc (e b c bc))
  · intro i a hit
    change root (p i) = f a at hit
    change f a ∈ (p i).val.dom
    rw [← hit]
    exact (p i).val.own
  · intro a hit
    obtain ⟨G0,h0⟩ := real 0
    obtain ⟨G1,h1⟩ := real 1
    refine ⟨fun m => ?_,fun m => ?_⟩
    · exact (o01.trans o12).not_ge (hit.le.trans (domain_le h0 m))
    · exact o12.not_ge (hit.le.trans (domain_le h1 m))
  · intro a hit
    change root (p 0) = f a at hit
    change f a ∈ (p 1).val.dom
    rw [← hit]
    exact (sees (pairs 0 1 (by decide)) o01).1
  · intro a hit
    change root (p 0) = f a at hit
    change f a ∈ (p 2).val.dom
    rw [← hit]
    exact (sees (pairs 0 2 (by decide)) (o01.trans o12)).1
  · intro a hit
    change root (p 1) = f a at hit
    change f a ∈ (p 2).val.dom
    rw [← hit]
    exact (sees (pairs 1 2 (by decide)) o12).1
  · intro a h0 h1
    exact o01.ne (h0.trans h1.symm)

end W868.ExactLinkAtlas

#print axioms W868.ExactLinkAtlas.merge_ordered
