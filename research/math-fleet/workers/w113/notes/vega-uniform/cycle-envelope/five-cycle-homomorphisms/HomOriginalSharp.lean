import HomSupportOriginal
import CycleHomLift
import WeightedFiveStability

open scoped BigOperators
open W113Vega13
open VegaBalancedCollapse VegaFibreLift
namespace VegaHomSupports.Physical
open VegaC00Primitive
open VegaCyclicFibres
open VegaCyclicFibres.Physical
noncomputable section

private theorem class_nonneg (r : Record) (w : Vertex → ℝ) (nn : ∀ v,0≤w v) :
    ∀ i, 0≤fiber (fiberMap r) w i := by
  intro i
  unfold fiber
  apply Finset.sum_nonneg
  intro v _
  by_cases h : fiberMap r v=i <;> simp [h,nn v]

private theorem original_symm {v q : Vertex} (h : Adj v q) : Adj q v := by
  have all : ∀ i j : Fin 13, FlatVega.graph i j → FlatVega.graph j i := by decide +kernel
  exact (FlatVega.graph_agrees q v).mpr (all _ _ ((FlatVega.graph_agrees v q).mp h))

private theorem cycle_upper (a : VegaWeightedFive.Point) (mass : (∑ i,a i)=1) :
    VegaWeightedFive.optimum a ≤ 1/50 := by
  by_cases light : ∀ i,0<VegaWeightedFive.deficit a i
  · have h := VegaWeightedFive.quantitative_bound a mass light
    have v : 0 ≤ VegaWeightedFive.variance a := by
      unfold VegaWeightedFive.variance VegaWeightedFive.total
      positivity
    have b : 0 ≤ VegaWeightedFive.imbalance a := by
      have p0 := light 0
      have p1 := light 1
      have p2 := light 2
      have p3 := light 3
      have p4 := light 4
      unfold VegaWeightedFive.imbalance VegaWeightedFive.total
      positivity
    linarith only [h,v,b]
  · push_neg at light
    obtain ⟨i,hi⟩ := light
    have h := VegaWeightedFive.optimum_le a i
    rw [VegaWeightedFive.pairCost, max_eq_left hi, zero_mul] at h
    linarith only [h]

/-- Every real weighting on any of the 56 covering supports has an original
half bounded by the explicit quotient minimum, including zero class masses. -/
theorem original_sparse_upper {r : Record} (mem : r∈VegaHomSupports.supports)
    (w : Vertex → ℝ) (nn : ∀ v,0≤w v) (mass : (∑ v,w v)=1)
    (within : ∀ v,w v≠0 → bit r.1 (FlatVega.flatten v).val=true) :
    ∃ x : Vertex → ℝ, (∀ v,0≤x v ∧ x v≤w v) ∧ (∑ v,x v)=1/2 ∧
      VegaTransport.form Adj x x / 2 ≤ VegaWeightedFive.optimum (fiber (fiberMap r) w) := by
  have cm := (fiber_mass (fiberMap r) w).trans mass
  obtain ⟨y,box,hm,eq⟩ :=
    (VegaWeightedFive.exact_cycle_minimum _ (class_nonneg r w nn) cm).1
  obtain ⟨fit,hmass,cost⟩ :=
    VegaHomLift.lift_le (fiberMap r) Adj cycleAdj w nn
      (original_forward mem w within) y box (1/2) hm
  exact ⟨conditionalLift (fiberMap r) w y,fit,hmass,cost.trans_eq eq⟩

/-- On all 56 complete faces, the exact upper bound 1/50 is reached exactly
when every class is balanced and every required supported edge is present. -/
theorem original_sharp_iff {r : Record} (mem : r∈VegaHomSupports.supports)
    (w : Vertex → ℝ) (nn : ∀ v,0≤w v) (mass : (∑ v,w v)=1)
    (within : ∀ v,w v≠0 → bit r.1 (FlatVega.flatten v).val=true) :
    IsLeast (feasibleEnergies Adj w (1/2)) (1/50) ↔
      (∀ i,fiber (fiberMap r) w i=1/5) ∧
      (∀ v q,w v≠0 → w q≠0 → cycleAdj (fiberMap r v) (fiberMap r q) → Adj v q) := by
  have cm := (fiber_mass (fiberMap r) w).trans mass
  constructor
  · intro sharp
    obtain ⟨x,fit,hm,ub⟩ := original_sparse_upper mem w nn mass within
    have lb := sharp.2 (show VegaTransport.form Adj x x/2 ∈ feasibleEnergies Adj w (1/2) from ⟨x,fit,hm,rfl⟩)
    have eq := le_antisymm (cycle_upper _ cm) (lb.trans ub)
    have bal := (VegaWeightedFive.optimum_eq_iff _ cm).mp eq
    refine ⟨bal,?_⟩
    intro v q hv hq adj
    by_contra missing
    have pv := lt_of_le_of_ne (nn v) (Ne.symm hv)
    have pq := lt_of_le_of_ne (nn q) (Ne.symm hq)
    obtain ⟨y,byx,ym,ycost⟩ := VegaHomLift.balanced_missing_edge_strict
      (fiberMap r) Adj w nn bal (original_forward mem w within) original_symm adj missing pv pq
    have ymin := sharp.2 (show VegaTransport.form Adj y y/2 ∈ feasibleEnergies Adj w (1/2) from ⟨y,byx,ym,rfl⟩)
    exact (not_lt_of_ge ymin) ycost
  · rintro ⟨bal,back⟩
    apply VegaBalancedCollapse.minimum_unordered (fiberMap r) Adj w nn bal
    intro v q hv hq
    exact ⟨original_forward mem w within v q hv hq,back v q hv hq⟩

end
end VegaHomSupports.Physical
#print axioms VegaHomSupports.Physical.original_sparse_upper
#print axioms VegaHomSupports.Physical.original_sharp_iff
