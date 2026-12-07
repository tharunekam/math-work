import W868Draft.AbelianCayley

namespace W868.AbelianRoot

open SimpleGraph

/-- Each common neighbor downstairs gives two upstairs: the positive and
negative copies of the same triangle based on its shared edge. -/
private noncomputable def pageMap {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.commonNeighbors a b ⊕ G.commonNeighbors a b →
      (lift G).commonNeighbors (point a) (point b)
  | .inl c => ⟨point (c : V), (point_adj G _ _).2 c.property.1, (point_adj G _ _).2 c.property.2⟩
  | .inr c => ⟨point a + point b - point (c : V), by
      refine ⟨⟨c,b,c.property.2.symm,?_⟩,⟨c,a,c.property.1.symm,?_⟩⟩ <;> unfold root <;> abel⟩

private theorem distinct_pages {V : Type*} {G : SimpleGraph V} {a b : V}
    (c d : G.commonNeighbors a b) : point (c : V) ≠ point a + point b - point (d : V) := by
  intro eq
  have h : root (c : V) a = root b (d : V) := by unfold root; rw [eq]; abel
  exact c.property.2.ne.symm (root_unique c.property.1.ne.symm d.property.2.ne h).1

/-- This is an exact description even when the set of common neighbours is infinite. -/
noncomputable def commonNeighborEquiv {V : Type*} (G : SimpleGraph V) {a b : V}
    (ab : G.Adj a b) : G.commonNeighbors a b ⊕ G.commonNeighbors a b ≃
      (lift G).commonNeighbors (point a) (point b) := by
  classical
  apply Equiv.ofBijective (pageMap G a b)
  constructor
  · intro p q h
    have val := congrArg Subtype.val h
    cases p with
    | inl c =>
      cases q with
      | inl d => exact congrArg Sum.inl (Subtype.ext (point_injective val))
      | inr d => exact (distinct_pages c d val).elim
    | inr c =>
      cases q with
      | inl d => exact (distinct_pages d c val.symm).elim
      | inr d =>
        change point a + point b - point (c : V) = point a + point b - point (d : V) at val
        exact congrArg Sum.inr (Subtype.ext (point_injective (sub_right_inj.mp val)))
  · intro z
    have az : (lift G).Adj (point a) z := z.property.1
    have bz : (lift G).Adj (point b) z := z.property.2
    obtain ⟨c,d,cd,hc⟩ := az.symm
    obtain ⟨i,j,ij,hj⟩ := bz
    have e : root b a - root c d = root i j := by rw [←hc,←hj]; unfold root; abel
    rcases root_difference ab.ne.symm cd.ne ij.ne e with ⟨bc,id,ja⟩ | ⟨ad,ib,jc⟩
    · subst c
      subst i
      subst j
      refine ⟨Sum.inr ⟨d,ij.symm,cd⟩,Subtype.ext ?_⟩
      change point a + point b - point d = z.val
      unfold root at hc
      linear_combination (norm := abel) -hc
    · subst d
      subst i
      subst j
      refine ⟨Sum.inl ⟨c,cd.symm,ij⟩,Subtype.ext ?_⟩
      change point c = z.val
      unfold root at hc
      linear_combination (norm := abel) -hc

end W868.AbelianRoot
#print axioms W868.AbelianRoot.commonNeighborEquiv
