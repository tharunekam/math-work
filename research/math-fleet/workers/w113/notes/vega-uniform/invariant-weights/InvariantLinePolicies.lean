import InvariantTwoPolicies
import BoxPolicy
import RayMaskBits

open scoped BigOperators
namespace VegaInvariantLinePolicies
open W113Vega13 VegaInvariantPolicies
open W113Vega13.AffineSelectors (energy)
open VegaC00Primitive (bit)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 0

abbrev Index := Fin 13
abbrev Mask := Fin 8192

/-- The invariant line capacities multiplied by 40; a half now has mass 20. -/
def cap40 (t : ℝ) (i : Index) : ℝ :=
  match i.val with
  | 0 | 3 | 11 | 12 => 4*t
  | 1 | 2 | 7 | 10 => 4-4*t
  | 4 => 4
  | _ => 5

theorem cap40_scale (t : ℝ) (i : Index) :
    cap40 t i = 40 * capacity (t/10) ((1-t)/10) (1/10) (1/8) i := by
  fin_cases i <;> simp [cap40,capacity] <;> ring

def fullSet (m : Mask) : Finset Index := Finset.univ.filter fun i => bit m.val i.val=true

theorem mem_full (m : Mask) (i : Index) : i∈fullSet m ↔ bit m.val i.val=true := by
  simp [fullSet]

def residual40 (t : ℝ) (m : Mask) : ℝ := 20 - ∑ i ∈ fullSet m, cap40 t i

theorem residual40_sum (t : ℝ) (m : Mask) :
    residual40 t m = 20 - ∑ i : Index, if bit m.val i.val=true then cap40 t i else 0 := by
  simp only [residual40,fullSet,Finset.sum_filter]

def rawPolicy (t : ℝ) (p : Index) (m : Mask) : Index → ℝ :=
  VegaBox.policy (cap40 t) 20 p (fullSet m)

theorem rawPolicy_apply (t : ℝ) (p : Index) (m : Mask) (i : Index) :
    rawPolicy t p m i = if i=p then residual40 t m else
      if bit m.val i.val=true then cap40 t i else 0 := by
  simp only [rawPolicy,VegaBox.policy,residual40,mem_full]

/-- Unordered cost in units of 1/1600 of the original cost. -/
def rawCost (t : ℝ) (p : Index) (m : Mask) : ℝ :=
  VegaTransport.form FlatVega.graph (rawPolicy t p m) (rawPolicy t p m)/2

structure Endpoint (t : ℝ) (p : Index) (m : Mask) : Prop where
  pivot_clear : bit m.val p.val=false
  full_positive : ∀ i : Index, bit m.val i.val=true → 0<cap40 t i
  residual_nonneg : 0≤residual40 t m
  residual_le : residual40 t m≤cap40 t p
  box : ∀ i, 0≤rawPolicy t p m i ∧ rawPolicy t p m i≤cap40 t i
  mass : (∑ i,rawPolicy t p m i)=20

theorem Endpoint.zero_capacity {t : ℝ} {p : Index} {m : Mask}
    (h : Endpoint t p m) (i : Index) (zero : cap40 t i=0) :
    bit m.val i.val=false ∧ rawPolicy t p m i=0 := by
  have val : rawPolicy t p m i=0 := le_antisymm ((h.box i).2.trans_eq zero) (h.box i).1
  cases b : bit m.val i.val with
  | false => exact ⟨rfl,val⟩
  | true =>
    have hp := h.full_positive i b
    rw [zero] at hp
    exact (lt_irrefl _ hp).elim

private def graph : SimpleGraph Index where
  Adj := FlatVega.graph
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel FlatVega.graph)

private def scaled (s : Vertex → ℝ) (i : Index) : ℝ := 40*s (FlatVega.flatten.symm i)

private theorem scale_energy (x : Index → ℝ) :
    VegaTransport.form FlatVega.graph (fun i => 40*x i) (fun i => 40*x i) =
      1600*VegaTransport.form FlatVega.graph x x := by
  unfold VegaTransport.form
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : FlatVega.graph i j <;> simp only [e,if_true,if_false,mul_zero] <;> ring

private theorem scaled_original_energy (s : Vertex → ℝ) :
    VegaTransport.form FlatVega.graph (scaled s) (scaled s) = 1600*energy Adj s := by
  let x : Index → ℝ := fun i => s (FlatVega.flatten.symm i)
  have pull : (fun v => x (FlatVega.flatten v))=s := by
    funext v
    simp only [x,Equiv.symm_apply_apply]
  calc
    _=1600*VegaTransport.form FlatVega.graph x x := scale_energy x
    _=1600*energy Adj s := by
      change 1600*energy FlatVega.graph x=1600*energy Adj s
      rw [←FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees x,pull]

/-- In particular this applies at t=0, where four original capacities vanish.
The representative has no zero-capacity full flags. -/
theorem original_half_to_mask (t : ℝ) (s : Vertex → ℝ) (fit : Feasible (lineCapacity t) s) :
    ∃ (p : Index) (m : Mask), Endpoint t p m ∧ rawCost t p m≤1600*(energy Adj s/2) := by
  have box (i : Index) : 0≤scaled s i ∧ scaled s i≤cap40 t i := by
    have old := fit.1 (FlatVega.flatten.symm i)
    simp only [lineCapacity,onOriginal,Equiv.apply_symm_apply] at old
    rw [cap40_scale]
    exact ⟨mul_nonneg (by norm_num) old.1,mul_le_mul_of_nonneg_left old.2 (by norm_num)⟩
  have mass : (∑ i,scaled s i)=20 := by
    unfold scaled
    rw [←Finset.mul_sum,FlatVega.flatten.symm.sum_comp s,fit.2]
    norm_num
  obtain ⟨p,F,hp,positive,r0,rp,bx,sm,monotone⟩ :=
    VegaBox.exists_policy_no_larger graph (cap40 t) (scaled s) 20 box mass
  obtain ⟨m,reps⟩ := VegaRayPolicies.MaskBits.represents (fun i => decide (i∈F))
  have repr : fullSet m=F := by
    ext i
    rw [mem_full,reps i] <;> simp
  have clear : bit m.val p.val=false := by simp [reps p,hp]
  have represented (i : Index) (h : bit m.val i.val=true) : i∈F := by
    rw [←repr]; exact (mem_full m i).2 h
  have ep : Endpoint t p m := by
    refine ⟨clear,fun i h => positive i (represented i h),?_,?_,?_,?_⟩
    · simpa only [residual40,repr] using r0
    · simpa only [residual40,repr] using rp
    · simpa only [rawPolicy,repr] using bx
    · simpa only [rawPolicy,repr] using sm
  have ordered : VegaTransport.form FlatVega.graph (rawPolicy t p m) (rawPolicy t p m) ≤
      VegaTransport.form FlatVega.graph (scaled s) (scaled s) := by
    change VegaBox.orderedEnergy graph (rawPolicy t p m) ≤ VegaBox.orderedEnergy graph (scaled s)
    simpa only [rawPolicy,repr] using monotone
  rw [scaled_original_energy] at ordered
  exact ⟨p,m,ep,by unfold rawCost; linarith only [ordered]⟩

/-- The caller supplies the finite 13-pivot, 12-free-bit lower certificate
only on its actual feasible residual interval. This conclusion quantifies over
all real original half selectors. -/
theorem original_lower_of_mask_checks (t K : ℝ)
    (checks : ∀ (p : Index) (m : Mask), bit m.val p.val=false →
      0≤residual40 t m → residual40 t m≤cap40 t p → K≤rawCost t p m) :
    ∀ s : Vertex → ℝ, Feasible (lineCapacity t) s → K/1600≤energy Adj s/2 := by
  intro s fit
  obtain ⟨p,m,h,bound⟩ := original_half_to_mask t s fit
  have lower := checks p m h.pivot_clear h.residual_nonneg h.residual_le
  linarith only [lower,bound]

/-- The masks 368 and 428 supply an attained upper witness. The real lower
proof must account for each feasible literal pivot/mask cost. -/
theorem line_isLeast_of_30 (t : ℝ) (lo : 0≤t) (hi : t≤1/4)
    (checks : ∀ (p : Index) (m : Mask), bit m.val p.val=false →
      0≤residual40 t m → residual40 t m≤cap40 t p → 30≤rawCost t p m) :
    IsLeast {z : ℝ | ∃ s : Vertex → ℝ, Feasible (lineCapacity t) s ∧ energy Adj s/2=z} (3/160) := by
  obtain ⟨⟨fit,eq⟩,_⟩ := equality_line_witnesses t lo hi
  refine ⟨⟨_,fit,eq⟩, ?_⟩
  rintro z ⟨s,hs,rfl⟩
  have lower := original_lower_of_mask_checks t 30 checks s hs
  linarith only [lower]

end
end VegaInvariantLinePolicies

#print axioms VegaInvariantLinePolicies.original_half_to_mask
#print axioms VegaInvariantLinePolicies.Endpoint.zero_capacity
#print axioms VegaInvariantLinePolicies.original_lower_of_mask_checks
#print axioms VegaInvariantLinePolicies.line_isLeast_of_30
