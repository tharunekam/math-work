/- SPDX-License-Identifier: Apache-2.0 -/
import W19WagnerTemplates
import W19PentagonGeometry

/-! Two induced pentagons sharing an oriented edge, with adjacent opposite vertices.
Their eight labelled vertices induce a cycle with two required and two optional
opposite chords. The argument uses triangle-freeness on the ambient graph. -/
namespace W19PentagonEdgeFrame
open W19WagnerTemplates (pair)
universe u

abbrev model := W19WagnerTemplates.model

/-- Cyclic order, with both common vertices taken from the first pentagon. -/
def points {V : Type u} {G : SimpleGraph V} (fc fd : SimpleGraph.cycleGraph 5 ↪g G) :
    Fin 8 → V
  | 0 => fc 0
  | 1 => fc 4
  | 2 => fc 3
  | 3 => fc 2
  | 4 => fc 1
  | 5 => fd 2
  | 6 => fd 3
  | 7 => fd 4

private def perimeterChords : List (Fin 8 × Fin 8) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),(0,4),(2,6)]

private theorem oriented : ∀ i j : Fin 8, (model false false).Adj i j →
    (i,j) ∈ perimeterChords ∨ (j,i) ∈ perimeterChords := by decide

private theorem optional : ∀ (p q : Bool) (i j : Fin 8), (model p q).Adj i j ↔
    (model false false).Adj i j ∨ (p=true ∧ pair 1 5 i j) ∨ (q=true ∧ pair 3 7 i j) := by decide

private theorem twoStep : ∀ i j : Fin 8, ¬(model false false).Adj i j →
    ¬pair 1 5 i j → ¬pair 3 7 i j →
    i=j ∨ ∃ k, (model false false).Adj i k ∧ (model false false).Adj k j := by decide

set_option maxRecDepth 12000 in
private theorem oddStep : ∀ i j : Fin 8, i≠j →
    (model false false).Adj i j ∨
    ∃ k l, (model false false).Adj i k ∧ (model false false).Adj k l ∧
      (model false false).Adj l j := by decide

/-- Every homomorphic image of the ten required edges in a triangle-free graph
is injective, and the only undecided adjacencies are the two indicated chords. -/
theorem induced_completion {V : Type u} (G : SimpleGraph V) (free : G.CliqueFree 3)
    (f : Fin 8 → V)
    (preserves : ∀ {i j}, (model false false).Adj i j → G.Adj (f i) (f j)) :
    ∃ p q, ∃ e : model p q ↪g G, ∀ i, e i=f i := by
  classical
  have close {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z) : ¬G.Adj x z :=
    fun xz => G.isIndepSet_neighborSet_of_triangleFree free y xy.symm yz xz.ne xz
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    rcases oddStep i j ne with edge | ⟨k,l,ik,kl,lj⟩
    · exact (preserves edge).ne eq
    · exact close (preserves ik) (preserves kl) (eq.symm ▸ (preserves lj).symm)
  let p := decide (G.Adj (f 1) (f 5))
  let q := decide (G.Adj (f 3) (f 7))
  have bit (a b i j : Fin 8) (h : pair a b i j) :
      G.Adj (f i) (f j) ↔ decide (G.Adj (f a) (f b))=true := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp
    · simpa using (G.adj_comm (f _) (f _))
  have edge (i j : Fin 8) : G.Adj (f i) (f j) ↔ (model p q).Adj i j := by
    rw [optional]
    constructor
    · intro adj
      by_cases base : (model false false).Adj i j
      · exact Or.inl base
      by_cases first : pair 1 5 i j
      · exact Or.inr (Or.inl ⟨(bit _ _ _ _ first).mp adj,first⟩)
      by_cases second : pair 3 7 i j
      · exact Or.inr (Or.inr ⟨(bit _ _ _ _ second).mp adj,second⟩)
      rcases twoStep i j base first second with rfl | ⟨k,ik,kj⟩
      · exact (adj.ne rfl).elim
      · exact (close (preserves ik) (preserves kj) adj).elim
    · rintro (base | ⟨one,h⟩ | ⟨one,h⟩)
      · exact preserves base
      · exact (bit _ _ _ _ h).mpr one
      · exact (bit _ _ _ _ h).mpr one
  exact ⟨p,q,⟨⟨f,inj⟩,fun {i j} => edge i j⟩,fun _ => rfl⟩

private theorem preserves_points {V : Type u} {G : SimpleGraph V}
    (fc fd : SimpleGraph.cycleGraph 5 ↪g G) (h0 : fc 0=fd 0) (h1 : fc 1=fd 1)
    (cd : G.Adj (fc 3) (fd 3)) {i j : Fin 8} (ij : (model false false).Adj i j) :
    G.Adj (points fc fd i) (points fc fd j) := by
  have side (x : Fin 8 × Fin 8) (hx : x∈perimeterChords) :
      G.Adj (points fc fd x.1) (points fc fd x.2) := by
    simp only [perimeterChords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp [points]
    all_goals first
      | exact cd
      | exact fc.map_rel_iff.mpr (by decide)
      | exact fd.map_rel_iff.mpr (by decide)
      | rw [h0]; exact fd.map_rel_iff.mpr (by decide)
      | rw [h1]; exact fd.map_rel_iff.mpr (by decide)
  rcases oriented i j ij with h | h
  · exact side _ h
  · exact (side _ h).symm

/-- The induced embedding realizes all eight prescribed points and stays in S. -/
theorem realize_points {V : Type u} (G : SimpleGraph V) (free : G.CliqueFree 3)
    {S : Set V} (fc fd : SimpleGraph.cycleGraph 5 ↪g G)
    (h0 : fc 0=fd 0) (h1 : fc 1=fd 1) (cd : G.Adj (fc 3) (fd 3))
    (sc : Set.range fc⊆S) (sd : Set.range fd⊆S) :
    ∃ p q, ∃ e : model p q ↪g G, (∀ i, e i=points fc fd i) ∧ Set.range e⊆S := by
  obtain ⟨p,q,e,he⟩ := induced_completion G free (points fc fd)
    (preserves_points fc fd h0 h1 cd)
  refine ⟨p,q,e,he,?_⟩
  rintro _ ⟨i,rfl⟩
  rw [he]
  fin_cases i <;> first | exact sc ⟨_,rfl⟩ | exact sd ⟨_,rfl⟩

theorem realize {V : Type u} (G : SimpleGraph V) (free : G.CliqueFree 3)
    {S : Set V} {a b c d : V} (cd : G.Adj c d)
    (fc fd : SimpleGraph.cycleGraph 5 ↪g G)
    (hc0 : fc 0=a) (hc1 : fc 1=b) (hc3 : fc 3=c)
    (hd0 : fd 0=a) (hd1 : fd 1=b) (hd3 : fd 3=d)
    (sc : Set.range fc⊆S) (sd : Set.range fd⊆S) :
    ∃ p q, ∃ e : model p q ↪g G, e 0=a ∧ e 4=b ∧ e 2=c ∧ e 6=d ∧ Set.range e⊆S := by
  obtain ⟨p,q,e,h,sub⟩ := realize_points G free fc fd (hc0.trans hd0.symm)
    (hc1.trans hd1.symm) (hc3.symm ▸ hd3.symm ▸ cd) sc sd
  exact ⟨p,q,e,(h 0).trans hc0,(h 4).trans hc1,(h 2).trans hc3,(h 6).trans hd3,sub⟩

end W19PentagonEdgeFrame
