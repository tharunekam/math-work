import EdgePentagons

namespace Ramsey552.AddEdge
open Ramsey552.EdgePentagons

variable {V : Type}

def Pair (u w p q : V) : Prop := (p=u ∧ q=w) ∨ (p=w ∧ q=u)

def addAdj (G : Graph V) (u w p q : V) : Prop := G.adj p q ∨ Pair u w p q

def Three (G : Graph V) (u w : V) : Prop := ∃ a x, G.adj u a ∧ G.adj a x ∧ G.adj x w

def Unique (E : V → V → Prop) : Prop :=
  ∀ {p q a b}, p≠q → E p a → E q a → E p b → E q b → a=b

/-- The original graph with exactly the proposed edge inserted still has
at most one common neighbor for each distinct pair of vertices. -/
def ExtendEdge (G : Graph V) (u w : V) : Prop :=
  ∃ H : Graph V, ∀ p q, H.adj p q ↔ addAdj G u w p q

private theorem addSymm (G : Graph V) {u w p q : V} (edge : addAdj G u w p q) :
    addAdj G u w q p := by
  rcases edge with old | ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (G.symm old)
  · exact Or.inr (Or.inr ⟨b,a⟩)
  · exact Or.inr (Or.inl ⟨b,a⟩)

private theorem pairSymm {u w p q : V} (h : Pair u w p q) : Pair u w q p := by
  rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact Or.inr ⟨hq,hp⟩
  · exact Or.inl ⟨hq,hp⟩

private theorem pairUnique {u w p q t : V} (h : Pair u w p q) (j : Pair u w p t) : q=t := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases j with ⟨c,d⟩ | ⟨c,d⟩ <;> subst_vars <;> rfl

private theorem pairEnd {u w p q a b : V} (h : Pair u w p q) (j : Pair u w a b) : a=p ∨ a=q := by
  rcases h with ⟨e,f⟩ | ⟨e,f⟩ <;> rcases j with ⟨g,i⟩ | ⟨g,i⟩ <;> subst_vars <;>
    first | exact Or.inl rfl | exact Or.inr rfl

/-- Traverse the other three sides of a newly created square. The opposite
vertices are distinct, so none of those sides can repeat the inserted edge. -/
private theorem traverse (G : Graph V) {u w s t a b : V} (pair : Pair u w s t)
    (sa : s≠a) (tb : t≠b) (ta : addAdj G u w t a)
    (ab : addAdj G u w a b) (bs : addAdj G u w b s) : Three G u w := by
  have ta₀ : G.adj t a := ta.resolve_right (fun h => sa (pairUnique (pairSymm pair) h))
  have bs₀ : G.adj b s := bs.resolve_right (fun h => tb (pairUnique pair (pairSymm h)))
  have at' : a≠t := fun h => G.loopless t (h ▸ ta₀)
  have ab₀ : G.adj a b := ab.resolve_right (fun h => (pairEnd pair h).elim (Ne.symm sa) at')
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨b,a,G.symm bs₀,G.symm ab₀,G.symm ta₀⟩
  · exact ⟨a,b,ta₀,ab₀,bs₀⟩

theorem unique_iff_no_three (G : Graph V) {u w : V} (nonedge : ¬G.adj u w) :
    Unique (addAdj G u w) ↔ ¬Three G u w := by
  constructor
  · rintro unique ⟨a,b,ua,ab,bw⟩
    have ub : u≠b := fun e => nonedge (e.symm ▸ bw)
    have aw : a≠w := fun e => nonedge (e ▸ ua)
    exact aw (unique ub (Or.inl ua) (Or.inl (G.symm ab))
      (Or.inr (Or.inl ⟨rfl,rfl⟩)) (Or.inl bw))
  · intro no x y a b xy xa ya xb yb
    by_cases eq : a=b
    · exact eq
    by_cases n₁ : Pair u w x a
    · exact False.elim (no (traverse G n₁ xy eq (addSymm G ya) yb (addSymm G xb)))
    by_cases n₂ : Pair u w y a
    · exact False.elim (no (traverse G n₂ (Ne.symm xy) eq (addSymm G xa) xb (addSymm G yb)))
    by_cases n₃ : Pair u w x b
    · exact False.elim (no (traverse G n₃ xy (Ne.symm eq) (addSymm G yb) ya (addSymm G xa)))
    by_cases n₄ : Pair u w y b
    · exact False.elim (no (traverse G n₄ (Ne.symm xy) (Ne.symm eq) (addSymm G xb) xa (addSymm G ya)))
    exact G.unique xy (xa.resolve_right n₁) (ya.resolve_right n₂) (xb.resolve_right n₃) (yb.resolve_right n₄)

/-- The extended graph, including all three graph axioms. -/
def extended (G : Graph V) {u w : V} (different : u≠w) (nonedge : ¬G.adj u w)
    (no : ¬Three G u w) : Graph V where
  adj := addAdj G u w
  symm := addSymm G
  loopless := by
    intro x e
    rcases e with old | ⟨p,q⟩ | ⟨q,p⟩
    · exact G.loopless x old
    · exact different (p.symm.trans q)
    · exact different (p.symm.trans q)
  unique := (unique_iff_no_three G nonedge).mpr no

/-- Inserting a missing edge between distinct endpoints preserves quadrilateral
freeness exactly when they have no original walk of length three. -/
theorem extend_iff_no_three (G : Graph V) {u w : V} (different : u≠w) (nonedge : ¬G.adj u w) :
    ExtendEdge G u w ↔ ¬Three G u w := by
  constructor
  · rintro ⟨H,edges⟩
    apply (unique_iff_no_three G nonedge).mp
    intro p q a b pq pa qa pb qb
    exact H.unique pq ((edges p a).mpr pa) ((edges q a).mpr qa) ((edges p b).mpr pb) ((edges q b).mpr qb)
  · intro no
    exact ⟨extended G different nonedge no,fun _ _ => Iff.rfl⟩

#print axioms unique_iff_no_three
#print axioms extended
#print axioms extend_iff_no_three
end Ramsey552.AddEdge
