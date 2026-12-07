import InvariantAverageLeaf
import TubeInterpolation
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators
namespace VegaInvariantEquality
open VegaInvariantSubdivision VegaInvariantSubdivision.Real VegaInvariantSubdivision.Leaf
open VegaInvariantPolicies W113Vega13
open W113Vega13.AffineSelectors (energy)

noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 0

/-- Numerators of the full-mask 3417, pivot 1 half, in fortieths at t=0 and t=1/4. -/
private def left : Nat → Nat
  | 1 => 2 | 4 | 10 => 4 | 6 | 8 => 5 | _ => 0
private def right : Nat → Nat
  | 0 | 3 | 11 => 1 | 4 => 4 | 6 | 8 => 5 | 10 => 3 | _ => 0

def competitor (t : ℝ) : Fin 13 → ℝ :=
  VegaTube.mix (4*t) (normalized left 40) (normalized right 40)

private theorem integer_checks :
    (∑ i : Fin 13, left i.val)=20 ∧ (∑ i : Fin 13, right i.val)=20 ∧
    bilinear left left=68 ∧ bilinear left right=58 ∧ bilinear right right=46 := by decide +kernel

private theorem symmetric : Symmetric FlatVega.graph := by
  change ∀ i j : Fin 13, FlatVega.graph i j → FlatVega.graph j i
  decide +kernel

private def selected3417 (i : Nat) : Bool :=
  decide (i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 10 ∨ i = 11)

private theorem mask3417 : ∀ i : Fin 13,
    (3417 : Nat).testBit i.val = selected3417 i.val := by decide +kernel

/-- The original full-set and pivot, including the limiting zero residual. -/
theorem competitor_coordinates (t : ℝ) (i : Fin 13) :
    competitor t i = if i.val=1 then (1-4*t)/20 else
      if (3417 : Nat).testBit i.val then capacity (t/10) ((1-t)/10) (1/10) (1/8) i else 0 := by
  rw [mask3417 i]
  fin_cases i <;> norm_num [competitor,VegaTube.mix,normalized,left,right,capacity,selected3417] <;> ring

private theorem normalized_half {x : Nat → Nat} (h : (∑ i : Fin 13, x i.val)=20) :
    (∑ i : Fin 13, normalized x 40 i) = 1/2 := by
  have hr : (∑ i : Fin 13, (x i.val:ℝ))=20 := by exact_mod_cast h
  simp only [normalized,← Finset.sum_div,hr]
  norm_num

theorem competitor_feasible (t : ℝ) (lo : 0≤t) (hi : t≤1/4) :
    Feasible (lineCapacity t) (onOriginal (competitor t)) := by
  have fit (i : Fin 13) : 0≤competitor t i ∧
      competitor t i≤capacity (t/10) ((1-t)/10) (1/10) (1/8) i := by
    constructor <;> fin_cases i <;>
      norm_num [competitor,VegaTube.mix,normalized,left,right,capacity] <;> linarith only [lo,hi]
  have mass := VegaTube.mix_mass (4*t) (1/2) (normalized left 40) (normalized right 40)
    (normalized_half integer_checks.1) (normalized_half integer_checks.2.1)
  exact ⟨fun v => fit (FlatVega.flatten v), (FlatVega.flatten.sum_comp (competitor t)).trans mass⟩

theorem competitor_feasible_iff (t : ℝ) :
    Feasible (lineCapacity t) (onOriginal (competitor t)) ↔ 0≤t ∧ t≤1/4 := by
  constructor
  · intro h
    have pos (i : Fin 13) : 0≤competitor t i := by
      simpa only [onOriginal,Equiv.apply_symm_apply] using (h.1 (FlatVega.flatten.symm i)).1
    have z := pos (0 : Fin 13)
    have r := pos (1 : Fin 13)
    norm_num [competitor,VegaTube.mix,normalized,left,right] at z r
    constructor <;> linarith only [z,r]
  · rintro ⟨lo,hi⟩
    exact competitor_feasible t lo hi

/-- The ordered original edge sum is divided by two exactly once. -/
theorem competitor_original_energy (t : ℝ) :
    energy Adj (onOriginal (competitor t))/2=(34-40*t-16*t^2)/1600 := by
  obtain ⟨_,_,e00,e01,e11⟩ := integer_checks
  unfold onOriginal
  rw [FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees (competitor t)]
  change VegaTransport.form FlatVega.graph (competitor t) (competitor t)/2=_
  unfold competitor
  rw [VegaTube.mix_energy FlatVega.graph symmetric]
  simp only [normalized_form,e00,e01,e11,VegaTube.bernstein]
  norm_num <;> ring

/-- Every global 3/160 minimum on the feasible part of the line lies no further
than the positive root of 4t²+10t−1. -/
theorem line_necessary_endpoint (t : ℝ) (lo : 0≤t) (hi : t≤1/4)
    (lower : ∀ s : Vertex → ℝ, Feasible (lineCapacity t) s → 3/160≤energy Adj s/2) :
    t≤(Real.sqrt 29-5)/4 := by
  have ec := lower _ (competitor_feasible t lo hi)
  rw [competitor_original_energy] at ec
  have quadratic : (4*t+5)^2≤29 := by nlinarith only [ec]
  have sq := Real.sq_sqrt (show (0:ℝ)≤29 by norm_num)
  have sr := Real.sqrt_nonneg (29:ℝ)
  have root : 4*t+5≤Real.sqrt 29 := by
    by_contra! larger
    have positive : 0<(4*t+5-Real.sqrt 29)*(4*t+5+Real.sqrt 29) :=
      mul_pos (sub_pos.mpr larger) (by linarith only [lo,sr])
    nlinarith only [positive,quadratic,sq]
  linarith only [root]

/-- A possible equality point in any certified average tetrahedron has the
original invariant capacity at a parameter inside the sharp irrational endpoint. -/
theorem average_necessary_endpoint (c : Cell) (wf : WellFormed c) (valid : verify c .average=true)
    (w : Fin 4 → ℝ) (inside : Contains c w)
    (lower : ∀ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s → 3/160≤energy Adj s/2) :
    0≤10*w 0 ∧ 10*w 0≤(Real.sqrt 29-5)/4 ∧ onOriginal (cap w)=lineCapacity (10*w 0) := by
  obtain ⟨lo,hi,onLine⟩ := average_line_parameter c wf valid w inside lower
  refine ⟨lo,line_necessary_endpoint _ lo hi ?_,onLine⟩
  intro s fit
  exact lower s (onLine.symm ▸ fit)

end
end VegaInvariantEquality
#print axioms VegaInvariantEquality.competitor_feasible_iff
#print axioms VegaInvariantEquality.competitor_original_energy
#print axioms VegaInvariantEquality.line_necessary_endpoint
#print axioms VegaInvariantEquality.average_necessary_endpoint
