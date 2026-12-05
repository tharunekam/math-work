import InvariantPlateauOriginalChecks
import InvariantPlateauPhysical
import InvariantPlateauBounds
import InvariantPhysicalUpper

open scoped BigOperators
namespace VegaInvariantPlateau
open VegaInvariantPolicies VegaInvariantLinePolicies VegaInvariantEquality W113Vega13
open W113Vega13.AffineSelectors (energy)
open VegaPlateauInteger (row checked verified)
open VegaInvariantSubdivision.Leaf (cap InvariantUpper ExtremalRange)

noncomputable section

/-- The actual set of unordered edge costs of real original half selectors. -/
def costs (w : Vertex → ℝ) : Set ℝ :=
  {z | ∃ s : Vertex → ℝ, Feasible w s ∧ energy Adj s/2=z}

def bandMinimum (t : ℝ) : ℝ := (30 + min 0 (4-40*t-16*t^2))/1600

theorem any_policy_lower (t : ℝ) (lo : 0≤t) (hi : t≤1/10) (p : Index) (m : Mask)
    (clear : VegaC00Primitive.bit m.val p.val=false)
    (nonneg : 0≤residual40 t m) (room : residual40 t m≤cap40 t p) :
    30 + min 0 (4-40*t-16*t^2) ≤ rawCost t p m := by
  let r := row p.val m.val
  have binding : r.residual.value t=residual40 t m ∧ r.slack.value t=cap40 t p-residual40 t m ∧
      r.gap.value t=rawCost t p m-30 := VegaInvariantLineBinding.original_coefficients t p m
  have accepted := VegaPlateauInteger.Checks.original_checked p m
  have good : verified r=true := by simpa [checked,clear,r] using accepted
  have lower := VegaPlateauInteger.verified_lower r good t lo hi
    (binding.1.symm ▸ nonneg) (binding.2.1.symm ▸ sub_nonneg.mpr room)
  rw [binding.2.2] at lower
  linarith only [lower]

/-- Exact value on the whole rational neighborhood on both sides of the switch. -/
theorem line_minimum (t : ℝ) (lo : 0≤t) (hi : t≤1/10) :
    IsLeast (costs (lineCapacity t)) (bandMinimum t) := by
  have quarter : t≤1/4 := by linarith
  have lower := original_lower_of_mask_checks t _ (any_policy_lower t lo hi)
  refine ⟨?_,?_⟩
  · rcases le_total (0:ℝ) (4-40*t-16*t^2) with first | second
    · obtain ⟨⟨fit,eq⟩,_⟩ := equality_line_witnesses t lo quarter
      refine ⟨_,fit,?_⟩
      rw [eq]
      norm_num [bandMinimum,min_eq_left first]
    · refine ⟨onOriginal (competitor t),(competitor_feasible_iff t).2 ⟨lo,quarter⟩,?_⟩
      rw [competitor_original_energy]
      simp only [bandMinimum,min_eq_right second]
      ring
  · rintro z ⟨s,fit,rfl⟩
    exact lower s fit

def theta : ℝ := (Real.sqrt 29-5)/4

theorem theta_between : 0≤theta ∧ theta≤1/10 := by
  have sq := Real.sq_sqrt (show (0:ℝ)≤29 by norm_num)
  have nonneg := Real.sqrt_nonneg (29:ℝ)
  have lower : (5:ℝ)≤Real.sqrt 29 := by
    by_contra! bad
    nlinarith only [sq,mul_neg_of_neg_of_pos (sub_neg.mpr bad) (show 0<Real.sqrt 29+5 by linarith only [nonneg])]
  have upper : Real.sqrt 29≤27/5 := by
    by_contra! bad
    nlinarith only [sq,mul_pos (sub_pos.mpr bad) (show 0<Real.sqrt 29+27/5 by linarith only [nonneg])]
  unfold theta
  constructor <;> linarith

theorem attainment (t : ℝ) (lo : 0≤t) (hi : t≤theta) :
    IsLeast (costs (lineCapacity t)) (3/160) := by
  have mark : 4*t+5≤Real.sqrt 29 := by unfold theta at hi; linarith
  have nonneg := Real.sqrt_nonneg (29:ℝ)
  have prod := mul_nonneg (sub_nonneg.mpr mark)
    (show 0≤Real.sqrt 29 + (4*t+5) by linarith only [lo,nonneg])
  have sq := Real.sq_sqrt (show (0:ℝ)≤29 by norm_num)
  have guard : 0≤4-40*t-16*t^2 := by nlinarith only [prod,sq]
  have val : bandMinimum t=3/160 := by norm_num [bandMinimum,min_eq_left guard]
  rw [←val]
  exact line_minimum t lo (hi.trans theta_between.2)

/-- Exactly the original normalized invariant weights on the specified closed
segment attain the maximum possible minimum unordered edge weight. -/
theorem original_extremizers (w : Fin 4 → ℝ) (pos : ∀ i, 0≤w i)
    (norm : 4*w 0+4*w 1+w 2+4*w 3=1) :
    IsLeast (costs (onOriginal (cap w))) (3/160) ↔
      ∃ t : ℝ, 0≤t ∧ t≤theta ∧ onOriginal (cap w)=lineCapacity t := by
  constructor
  · intro attained
    have above (s : Vertex → ℝ) (fit : Feasible (onOriginal (cap w)) s) :
        3/160≤energy Adj s/2 := attained.2 ⟨s,fit,rfl⟩
    have range := (VegaInvariantSubdivision.Leaf.original_invariant_upper_and_range w pos norm).2 above
    exact ⟨10*w 0,range.1,range.2.1,range.2.2⟩
  · rintro ⟨t,lo,hi,eq⟩
    rw [eq]
    exact attainment t lo hi

end
end VegaInvariantPlateau
#print axioms VegaInvariantPlateau.line_minimum
#print axioms VegaInvariantPlateau.attainment
#print axioms VegaInvariantPlateau.original_extremizers
