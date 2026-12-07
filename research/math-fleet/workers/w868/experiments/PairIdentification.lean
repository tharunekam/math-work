import Mathlib.Combinatorics.SimpleGraph.Basic

namespace W868.PairIdentification

open SimpleGraph

variable {V : Type*}

/-- An explicit ordered presentation of a four-clique. -/
def FourFree (R : V → V → Prop) : Prop :=
  ∀ a b c d, R a b → R a c → R a d → R b c → R b d → R c d → False

/-- Merge the neighbourhood of `y` into `x`; later restrict to vertices other than `y`. -/
def Merged (R : V → V → Prop) (x y a b : V) : Prop :=
  R a b ∨ (a = x ∧ R y b) ∨ (b = x ∧ R a y)

/-- A triangle in the union of the two open neighbourhoods. -/
def UnionTriangle (R : V → V → Prop) (x y : V) : Prop :=
  ∃ a b c, R a b ∧ R a c ∧ R b c ∧
    (R x a ∨ R y a) ∧ (R x b ∨ R y b) ∧ (R x c ∨ R y c)

theorem merged_symm (G : SimpleGraph V) {x y a b : V}
    (h : Merged G.Adj x y a b) : Merged G.Adj x y b a := by
  rcases h with h | ⟨e,h⟩ | ⟨e,h⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr ⟨e,h.symm⟩)
  · exact Or.inr (Or.inl ⟨e,h.symm⟩)

theorem merged_loopless (G : SimpleGraph V) {x y a : V} (miss : ¬ G.Adj x y) :
    ¬ Merged G.Adj x y a a := by
  rintro (h | ⟨rfl,h⟩ | ⟨rfl,h⟩)
  · exact h.ne rfl
  · exact miss h.symm
  · exact miss h

private theorem merged_away (G : SimpleGraph V) {x y a b : V}
    (ha : a ≠ x) (hb : b ≠ x) (h : Merged G.Adj x y a b) : G.Adj a b := by
  rcases h with h | ⟨e,_⟩ | ⟨e,_⟩
  · exact h
  · exact False.elim (ha e)
  · exact False.elim (hb e)

private theorem merged_center (G : SimpleGraph V) {x y a : V} (miss : ¬ G.Adj x y)
    (h : Merged G.Adj x y x a) : G.Adj x a ∨ G.Adj y a := by
  rcases h with h | ⟨_,h⟩ | ⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (miss h)

/-- The only new four-cliques possible under one identification are witnessed by
triangles inside the union of its two old open neighbourhoods. -/
theorem fourFree_merged_iff (G : SimpleGraph V) {x y : V} (miss : ¬ G.Adj x y)
    (free : FourFree G.Adj) :
    FourFree (Merged G.Adj x y) ↔ ¬ UnionTriangle G.Adj x y := by
  constructor
  · rintro h ⟨a,b,c,ab,ac,bc,xa,xb,xc⟩
    have edge {p : V} (e : G.Adj x p ∨ G.Adj y p) : Merged G.Adj x y x p :=
      e.elim Or.inl fun f => Or.inr (Or.inl ⟨rfl,f⟩)
    exact h x a b c (edge xa) (edge xb) (edge xc) (Or.inl ab) (Or.inl ac) (Or.inl bc)
  · intro none
    have center {a b c : V} (xa : Merged G.Adj x y x a) (xb : Merged G.Adj x y x b)
        (xc : Merged G.Adj x y x c) (ab : Merged G.Adj x y a b)
        (ac : Merged G.Adj x y a c) (bc : Merged G.Adj x y b c) : False := by
      have ne {p : V} (e : Merged G.Adj x y x p) : p ≠ x := by
        rintro rfl
        exact merged_loopless G miss e
      exact none ⟨a,b,c,merged_away G (ne xa) (ne xb) ab,
        merged_away G (ne xa) (ne xc) ac, merged_away G (ne xb) (ne xc) bc,
        merged_center G miss xa,merged_center G miss xb,merged_center G miss xc⟩
    intro a b c d ab ac ad bc bd cd
    by_cases ha : a = x
    · subst a
      exact center ab ac ad bc bd cd
    by_cases hb : b = x
    · subst b
      exact center (merged_symm G ab) bc bd ac ad cd
    by_cases hc : c = x
    · subst c
      exact center (merged_symm G ac) (merged_symm G bc) cd ab ad bd
    by_cases hd : d = x
    · subst d
      exact center (merged_symm G ad) (merged_symm G bd) (merged_symm G cd) ab ac bc
    exact free a b c d (merged_away G ha hb ab) (merged_away G ha hc ac)
      (merged_away G ha hd ad) (merged_away G hb hc bc)
      (merged_away G hb hd bd) (merged_away G hc hd cd)

/-- A graph on exactly the retained vertices. -/
def quotientGraph (G : SimpleGraph V) {x y : V} (miss : ¬ G.Adj x y) :
    SimpleGraph {z : V // z ≠ y} where
  Adj a b := Merged G.Adj x y a.1 b.1
  symm := by
    constructor
    intro a b h
    exact merged_symm G h
  loopless := ⟨fun _ => merged_loopless G miss⟩

theorem quotient_free (G : SimpleGraph V) {x y : V} (miss : ¬ G.Adj x y)
    (free : FourFree G.Adj) (none : ¬ UnionTriangle G.Adj x y) :
    FourFree (quotientGraph G miss).Adj := by
  intro a b c d
  exact (fourFree_merged_iff G miss free).mpr none a.1 b.1 c.1 d.1

section
variable [DecidableEq V] {x y : V}

def collapse (different : x ≠ y) (a : V) : {z : V // z ≠ y} :=
  if h : a = y then ⟨x,different⟩ else ⟨a,h⟩

theorem collapse_adj (G : SimpleGraph V) (diff : x ≠ y) (miss : ¬ G.Adj x y)
    {a b : V} (ab : G.Adj a b) :
    (quotientGraph G miss).Adj (collapse diff a) (collapse diff b) := by
  change Merged G.Adj x y (collapse diff a).1 (collapse diff b).1
  by_cases ha : a = y
  · subst a
    have hb : b ≠ y := ab.ne.symm
    simpa [collapse, hb] using
      (show Merged G.Adj x y x b from Or.inr (Or.inl ⟨rfl,ab⟩))
  by_cases hb : b = y
  · subst b
    simpa [collapse, ha] using
      (show Merged G.Adj x y a x from Or.inr (Or.inr ⟨rfl,ab⟩))
  simpa [collapse, ha, hb] using
    (show Merged G.Adj x y a b from Or.inl ab)

theorem pullback_colouring (G : SimpleGraph V) (diff : x ≠ y) (miss : ¬ G.Adj x y)
    {C : Type*} (c : {z : V // z ≠ y} → C)
    (proper : ∀ a b, (quotientGraph G miss).Adj a b → c a ≠ c b) :
    ∀ a b, G.Adj a b → c (collapse diff a) ≠ c (collapse diff b) :=
  fun _ _ ab => proper _ _ (collapse_adj G diff miss ab)

/-- Every edge of the smaller graph lifts to an actual edge of the original graph.
Consequently the old unoriented edge list can be mapped entrywise without increasing its length. -/
theorem lift_edge (G : SimpleGraph V) (diff : x ≠ y) (miss : ¬ G.Adj x y)
    (a b : {z : V // z ≠ y}) (h : (quotientGraph G miss).Adj a b) :
    ∃ i j : V, G.Adj i j ∧ collapse diff i = a ∧ collapse diff j = b := by
  have fixed (p : {z : V // z ≠ y}) : collapse diff p.1 = p := by
    apply Subtype.ext
    simp [collapse,p.2]
  have folded (p : {z : V // z ≠ y}) (hp : p.1 = x) : collapse diff y = p := by
    apply Subtype.ext
    simp [collapse,hp]
  rcases h with e | ⟨ex,e⟩ | ⟨ex,e⟩
  · exact ⟨a.1,b.1,e,fixed a,fixed b⟩
  · exact ⟨y,b.1,e,folded a ex,fixed b⟩
  · exact ⟨a.1,y,e,fixed a,folded b ex⟩

/-- An old budget of `m` unoriented edge slots is also a budget for the quotient. -/
theorem edge_budget (G : SimpleGraph V) (diff : x ≠ y) (miss : ¬ G.Adj x y)
    {m : Nat} (first second : Fin m → V)
    (cover : ∀ i j, G.Adj i j → ∃ k, (first k = i ∧ second k = j) ∨
      (first k = j ∧ second k = i)) (a b : {z : V // z ≠ y})
    (h : (quotientGraph G miss).Adj a b) :
    ∃ k, (collapse diff (first k) = a ∧ collapse diff (second k) = b) ∨
      (collapse diff (first k) = b ∧ collapse diff (second k) = a) := by
  obtain ⟨i,j,edge,hi,hj⟩ := lift_edge G diff miss a b h
  obtain ⟨k,hk⟩ := cover i j edge
  rcases hk with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨k,Or.inl ⟨(congrArg (collapse diff) h1).trans hi,
      (congrArg (collapse diff) h2).trans hj⟩⟩
  · exact ⟨k,Or.inr ⟨(congrArg (collapse diff) h1).trans hj,
      (congrArg (collapse diff) h2).trans hi⟩⟩

end
end W868.PairIdentification

#print axioms W868.PairIdentification.fourFree_merged_iff
#print axioms W868.PairIdentification.quotient_free
#print axioms W868.PairIdentification.pullback_colouring
#print axioms W868.PairIdentification.edge_budget
