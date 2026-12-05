import FactorEngine

/-! Bounded degree prescriptions and factors close to the minimum degree
in finite quadrilateral-free graphs. -/
namespace Ramsey552.BoundedFactors
open SimpleGraph GraphIncidence GadgetCardinality
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The cut estimates permit a different positive degree at each vertex. -/
theorem prescribed (G : SimpleGraph V) [DecidableRel G.Adj] (free : ¬(cycleGraph 4).IsContained G)
    {d c b : Nat} (lower : ∀ v, d≤G.degree v) (near : Fintype.card V≤(d+c)^2)
    (scale : 45*c+240<d) (mix : (4*b+2)+(3*(2*b+1)+1)*(c+(4*b+2))≤d)
    (f : V→Nat) (lo : ∀ v, 1≤f v) (hi : ∀ v, f v≤b) (even : (∑ v,f v)%2=0) :
    ∃ F : SimpleGraph V, F≤G ∧ ∀ [DecidableRel F.Adj] (v : V), F.degree v=f v := by
  classical
  have margin : b+1≤d := by
    have h := (Nat.le_add_right (4*b+2) _).trans mix
    omega
  let spare := fun v => G.degree v-f v
  let g := incidence G spare
  let vs := GraphTutte.enumeration V
  let ps := GraphTutte.enumeration (Port G)
  let qs := GraphTutte.enumeration (Dummy spare)
  have law (v : V) : spare v+f v=G.degree v := Nat.sub_add_cancel (by
    have := lower v; have := hi v; omega)
  have popLaw (v : V) :
      FiniteRestore.pop g.atDummy v qs.elems+f v=FiniteRestore.pop g.atPort v ps.elems := by
    rw [GraphIncidence.dummy_population G spare,GraphIncidence.port_population G spare]
    exact law v
  have cuts := FactorCuts.tutteConditions g vs ps qs f popLaw (fun live =>
    GraphOriginalCuts.cuts G spare f vs ps qs live free d c b lower near scale mix margin lo hi even)
  obtain ⟨mate⟩ := GraphGadgetMate.mate_of_bounds g (tokens ps qs) cuts
  exact GraphIncidence.prescribedSubgraph G spare vs ps qs f law mate

/-- With the square-root deficit and demand bound fixed, every positive
degree prescription of even total is realized on all sufficiently large hosts. -/
theorem eventual_prescribed (c b : Nat) : ∃ B : Nat, ∀ d≥B,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬(cycleGraph 4).IsContained G →
    Fintype.card V≤(d+c)^2 → (∀ v, d≤G.degree v) → ∀ f : V→Nat,
    (∀ v, 1≤f v) → (∀ v, f v≤b) → (∑ v,f v)%2=0 →
    ∃ F : SimpleGraph V, F≤G ∧ ∀ [DecidableRel F.Adj] (v : V), F.degree v=f v := by
  refine ⟨(45*c+241)+((4*b+2)+(3*(2*b+1)+1)*(c+(4*b+2))),?_⟩
  intro d large V finite eq G inst free near lower f lo hi even
  exact prescribed G free lower near (by omega) (by omega) f lo hi even

/-- Every degree a bounded distance below the guaranteed minimum occurs,
including odd degrees at even orders. The handshake condition is explicit. -/
theorem near_minimum (c loss : Nat) : ∃ B : Nat, ∀ d≥B,
    ∀ (V : Type) [Fintype V] [DecidableEq V], ∀ k,
    k<d → d≤k+loss → (Fintype.card V*k)%2=0 →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ¬(cycleGraph 4).IsContained G →
    Fintype.card V≤(d+c)^2 → (∀ v, d≤G.degree v) →
    ∃ H : SimpleGraph V, H≤G ∧ ∀ [DecidableRel H.Adj] (v : V), H.degree v=k := by
  classical
  let b := 2*c+2+loss
  obtain ⟨B,hB⟩ := eventual_prescribed c b
  refine ⟨B+(c+2)^2,?_⟩
  intro d large V finite eq k kd close parity G inst free near lower
  let f := fun v => G.degree v-k
  have kl (v : V) : k≤G.degree v := Nat.le_trans (Nat.le_of_lt kd) (lower v)
  have low (v : V) : 1≤f v := by have := lower v; dsimp [f]; omega
  have high (v : V) : f v≤b := by
    have cap := Erdos552.DegreeThreshold.degreeUpper near (GraphDegree.local_degree_bound G free d lower v) (by omega)
    dsimp [f,b]; omega
  have add : (∑ v,f v) + ∑ _v : V,k = ∑ v,G.degree v := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (kl v))
  have constant : (∑ _v : V,k)=Fintype.card V*k := by simp
  rw [constant,G.sum_degrees_eq_twice_card_edges] at add
  have even : (∑ v,f v)%2=0 := by omega
  obtain ⟨F,sub,deg⟩ := hB d (by omega) V G free near lower f low high even
  exact GraphFactorLocal.complement_factor G F sub k kl (fun v => deg v)

#print axioms prescribed
#print axioms eventual_prescribed
#print axioms near_minimum
end Ramsey552.BoundedFactors
