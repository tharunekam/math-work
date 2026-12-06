module
prelude
public import PrimitiveQuadFibres

@[expose] public section
namespace Erdos41.PairRowCharges
open IntegerHistogram

/-- Pair coefficients can be chosen independently, subject only to their
two vertex charges. This includes rounded square roots and zero charges. -/
theorem row_charge (p q a b c d : Int) (hp : 2*p^2≤a+b) (hq : 2*q^2≤c+d) :
    4*(p*q)≤a+b+c+d := by
  have squares : (p-q)^2=p^2+q^2-2*(p*q) := by grind
  have positive := Int.sq_nonneg (p-q)
  omega

private theorem total_four {α : Type} (rows : List α) (f : α → Int) :
    total (fun r => 4*f r) rows=4*total f rows := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih => simp only [total,ih]; omega

/-- Fixed-discrepancy estimate for genuine B₃ rows with arbitrary pair
coefficients. The charge function is nonnegative at each vertex. -/
theorem primitive_budget (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (rows : List PrimitiveQuadFibres.Quad) (sites : List Nat) (distinct : rows.Nodup)
    (valid : ∀r∈rows,PrimitiveQuadFibres.Admissible P r)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (d : Int) (fixed : ∀r∈rows,(r.a:Int)+r.b-r.c-r.e=d)
    (charge : Nat → Int) (positive : ∀x,0≤charge x) (pair : Nat → Nat → Int)
    (cap : ∀x∈sites,∀y∈sites,2*(pair x y)^2≤charge x+charge y) :
    total (fun r : PrimitiveQuadFibres.Quad => pair r.a r.b * pair r.c r.e) rows ≤
      2*total charge sites := by
  have marg := PrimitiveQuadFibres.marginals P unique rows sites distinct valid covered d fixed
  have bound (coord : PrimitiveQuadFibres.Quad → Nat)
      (hc : coord∈[PrimitiveQuadFibres.Quad.a,PrimitiveQuadFibres.Quad.b,
        PrimitiveQuadFibres.Quad.c,PrimitiveQuadFibres.Quad.e]) :=
    PrimitiveQuarticMass.marginal rows sites coord charge positive (marg coord hc).1
      (marg coord hc).2
  have ma := bound PrimitiveQuadFibres.Quad.a (by simp)
  have mb := bound PrimitiveQuadFibres.Quad.b (by simp)
  have mc := bound PrimitiveQuadFibres.Quad.c (by simp)
  have me := bound PrimitiveQuadFibres.Quad.e (by simp)
  have summed := PrimitiveQuarticMass.total_mono rows
    (fun r : PrimitiveQuadFibres.Quad => 4*(pair r.a r.b * pair r.c r.e))
    (fun r => charge r.a + charge r.b + charge r.c + charge r.e)
    (fun r hr => row_charge _ _ _ _ _ _
      (cap _ (covered r hr).1 _ (covered r hr).2.1)
      (cap _ (covered r hr).2.2.1 _ (covered r hr).2.2.2))
  rw [total_four,PrimitiveQuarticMass.total_add,PrimitiveQuarticMass.total_add,
    PrimitiveQuarticMass.total_add] at summed
  omega

private theorem three_support {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀ s, s ∈ [a,b,c] → P s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

/-- At an old nonzero gap every pair-sum discrepancy row consists of the
gap endpoints and the same third entry. This includes both diagonal pairs. -/
theorem old_gap_row {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {x y a b c e : Nat} (hx : P x) (hy : P y) (ha : P a) (hb : P b)
    (hc : P c) (he : P e) (different : x ≠ y) (eqSum : a+b+y=c+e+x) :
    ∃ z, ((a=x ∧ b=z) ∨ (b=x ∧ a=z)) ∧ ((c=y ∧ e=z) ∨ (e=y ∧ c=z)) := by
  have p : ([a,b,y] : List Nat).Perm [c,e,x] :=
    hP _ _ (three_support ha hb hy) (three_support hc he hx) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have xm : x ∈ ([a,b,y] : List Nat) := p.mem_iff.mpr (.tail _ (.tail _ (.head _)))
  have ym : y ∈ ([c,e,x] : List Nat) := p.mem_iff.mp (.tail _ (.tail _ (.head _)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at xm ym
  rcases xm with ax | bx | bad
  · refine ⟨b, Or.inl ⟨ax.symm,rfl⟩, ?_⟩
    rcases ym with cy | ey | bad
    · exact Or.inl ⟨cy.symm, by omega⟩
    · exact Or.inr ⟨ey.symm, by omega⟩
    · exact (different bad.symm).elim
  · refine ⟨a, Or.inr ⟨bx.symm,rfl⟩, ?_⟩
    rcases ym with cy | ey | bad
    · exact Or.inl ⟨cy.symm, by omega⟩
    · exact Or.inr ⟨ey.symm, by omega⟩
    · exact (different bad.symm).elim
  · exact (different bad).elim

end Erdos41.PairRowCharges

#print axioms Erdos41.PairRowCharges.primitive_budget
#print axioms Erdos41.PairRowCharges.old_gap_row
