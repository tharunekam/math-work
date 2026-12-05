import GraphGadgetMate
import GraphOriginalCuts

/-! Spanning even-regular factors in quadrilateral-free graphs near the square-root degree bound. -/
namespace Ramsey552.GraphRegular
open SimpleGraph Ramsey552.GraphIncidence Ramsey552.GadgetCardinality

/-- For each fixed loss c, every sufficiently large quadrilateral-free graph
with degree at least floor(sqrt n)−c contains a spanning factor of the largest
even degree at most floor(sqrt n)−c−1. -/
theorem scheduled (c : Nat) : ∃ B : Nat, ∀ n ≥ B,
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], ¬ (cycleGraph 4).IsContained G →
    (∀ v, n.sqrt ≤ G.degree v+c) →
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ ∀ [DecidableRel H.Adj] (v : Fin n),
        H.degree v=2*((n.sqrt-c-1)/2) := by
  classical
  obtain ⟨B,hB⟩ := Erdos552.FactorCut.scheduledDemands c
  refine ⟨B,?_⟩
  intro n hn G _ free low
  let d := n.sqrt-c
  let k := 2*((n.sqrt-c-1)/2)
  let C := c+1
  let b := 2*C+4
  let spare : Fin n → Nat := fun _ => k
  let f : Fin n → Nat := fun v => G.degree v-k
  let g := incidence G spare
  let vs := GraphTutte.enumeration (Fin n)
  let ps := GraphTutte.enumeration (Port G)
  let qs := GraphTutte.enumeration (Dummy spare)
  obtain ⟨kpos,even,near,scale,mix,dem⟩ := hB n hn
  have lower (v : Fin n) : d ≤ G.degree v := by have := low v; dsimp [d]; omega
  have demand (v : Fin n) : 1 ≤ f v ∧ f v ≤ b := by
    apply dem (G.degree v) (lower v)
    simpa using GraphDegree.local_degree_bound G free d lower v
  have kl (v : Fin n) : k ≤ G.degree v := by
    have h := (demand v).1
    change 1 ≤ G.degree v-k at h
    omega
  have law (v : Fin n) : spare v+f v=G.degree v := Nat.add_sub_of_le (kl v)
  have popLaw (v : Fin n) :
      FiniteRestore.pop g.atDummy v qs.elems+f v=FiniteRestore.pop g.atPort v ps.elems := by
    rw [GraphIncidence.dummy_population G spare,GraphIncidence.port_population G spare]
    exact law v
  have margin : b+1 ≤ d := by
    have hx : 4*b+2 ≤ d := (Nat.le_add_right _ _).trans mix
    omega
  have evenSum : (∑ v,f v)%2=0 := GraphOriginalCuts.even_demands G k even kl
  have cuts := FactorCuts.tutteConditions g vs ps qs f popLaw (fun live =>
    GraphOriginalCuts.cuts G spare f vs ps qs live free d C b lower (by simpa using near)
      scale mix margin (fun v => (demand v).1) (fun v => (demand v).2) evenSum)
  obtain ⟨mate⟩ := GraphGadgetMate.mate_of_bounds g (tokens ps qs) cuts
  obtain ⟨F,sub,deg⟩ := GraphIncidence.prescribedSubgraph G spare vs ps qs f law mate
  exact GraphFactorLocal.complement_factor G F sub k kl (fun v => deg v)

end Ramsey552.GraphRegular

#print axioms Ramsey552.GraphRegular.scheduled
