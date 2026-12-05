import PatternSoundness

namespace Erdos132.PatternRestriction
open Erdos132.PlanarGram Erdos132.PatternSoundness

abbrev Colouring (n k : ℕ) := Fin n → Fin n → Fin k

def label {n k : ℕ} (c : Colouring n k) (i j : Fin n) : Fin k := c (min i j) (max i j)

/-- The enumeration uses only entries above the diagonal. -/
def Realizable {n k : ℕ} (c : Colouring n k) : Prop :=
  ∃ (p : Fin n → Plane) (x : Fin k → ℝ), Function.Injective p ∧ Function.Injective x ∧
    ∀ i j, i < j → sqDist (p i) (p j) = x (c i j)

/-- The explicit site and colour maps give a checkable witness even if
the embedding permutes the order of the vertices. -/
structure Embedding {m a n b : ℕ} (c : Colouring m a) (d : Colouring n b) where
  site : Fin m ↪ Fin n
  colour : Fin a ↪ Fin b
  edges : ∀ i j, i ≠ j → label d (site i) (site j) = colour (label c i j)

theorem restrict_realization {m a n b : ℕ} {c : Colouring m a} {d : Colouring n b}
    (f : Embedding c d) (h : Realizable d) : Realizable c := by
  obtain ⟨p,x,hp,hx,edge⟩ := h
  refine ⟨p ∘ f.site, x ∘ f.colour, hp.comp f.site.injective, hx.comp f.colour.injective, ?_⟩
  intro i j hij
  have ne : f.site i ≠ f.site j := f.site.injective.ne hij.ne
  have h := realizes_table p d x edge (f.site i) (f.site j)
  change sqDist (p (f.site i)) (p (f.site j)) = x (f.colour (c i j))
  change sqDist (p (f.site i)) (p (f.site j)) =
    (if f.site i = f.site j then 0 else x (label d (f.site i) (f.site j))) at h
  rw [if_neg ne,f.edges i j hij.ne] at h
  simpa only [label,min_eq_left hij.le,max_eq_right hij.le] using h

theorem forbidden_subpattern {m a n b : ℕ} {c : Colouring m a} {d : Colouring n b}
    (f : Embedding c d) (h : ¬ Realizable c) : ¬ Realizable d := fun hd =>
  h (restrict_realization f hd)

/-- Embedding certificates compose, allowing a branch to cite an earlier exclusion. -/
def Embedding.comp {l t m a n b : ℕ} {c : Colouring l t} {d : Colouring m a}
    {e : Colouring n b} (g : Embedding d e) (f : Embedding c d) : Embedding c e where
  site := f.site.trans g.site
  colour := f.colour.trans g.colour
  edges := by
    intro i j h
    change label e (g.site (f.site i)) (g.site (f.site j)) = g.colour (f.colour (label c i j))
    rw [g.edges _ _ (f.site.injective.ne h), f.edges _ _ h]

/-- Exact relabelling preserves the number of directed edges in every colour. -/
def pairEquiv {n k : ℕ} {c d : Colouring n k} (v : Equiv.Perm (Fin n))
    (u : Equiv.Perm (Fin k))
    (h : ∀ i j, i ≠ j → label d (v i) (v j) = u (label c i j)) (r : Fin k) :
    {p : Fin n × Fin n // p.1 ≠ p.2 ∧ label c p.1 p.2 = r} ≃
    {q : Fin n × Fin n // q.1 ≠ q.2 ∧ label d q.1 q.2 = u r} where
  toFun p := ⟨(v p.val.1,v p.val.2),v.injective.ne p.property.1,
    (h _ _ p.property.1).trans (congrArg u p.property.2)⟩
  invFun q := by
    let i := v.symm q.val.1
    let j := v.symm q.val.2
    have ne : i ≠ j := v.symm.injective.ne q.property.1
    refine ⟨(i,j),ne,u.injective ?_⟩
    rw [← h i j ne]
    simpa only [i,j,Equiv.apply_symm_apply] using q.property.2
  left_inv p := by apply Subtype.ext; simp
  right_inv q := by apply Subtype.ext; simp

theorem multiplicity_eq_of_relabelling {n k : ℕ} {c d : Colouring n k}
    (v : Equiv.Perm (Fin n)) (u : Equiv.Perm (Fin k))
    (h : ∀ i j, i ≠ j → label d (v i) (v j) = u (label c i j)) (r : Fin k) :
    Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2 ∧ label c p.1 p.2 = r} / 2 =
    Fintype.card {q : Fin n × Fin n // q.1 ≠ q.2 ∧ label d q.1 q.2 = u r} / 2 :=
  congrArg (fun m : ℕ => m/2) (Fintype.card_congr (pairEquiv v u h r))

end Erdos132.PatternRestriction

#print axioms Erdos132.PatternRestriction.restrict_realization
#print axioms Erdos132.PatternRestriction.forbidden_subpattern
#print axioms Erdos132.PatternRestriction.Embedding.comp
#print axioms Erdos132.PatternRestriction.multiplicity_eq_of_relabelling
