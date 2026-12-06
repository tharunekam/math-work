module

prelude
public import SamePrimeDrift
public import DirectedDensityCriterion

@[expose] public section
namespace Erdos41.BilateralCountingCriterion
open Set Filter CubicDilationObstruction CubicSlowVariation
open DirectedCountFrequency SamePrimeDrift DirectedDensityCriterion
open scoped Topology

noncomputable def sideCount (A : Set ℕ) (q : ℕ) (s : Bool) (δ : ℝ) (N : ℕ) :=
  (occurrences (Site A q s δ) N).card

noncomputable def twoSigns (A : Set ℕ) (q : ℕ) (δ : ℝ) (N : ℕ) :=
  min (sideCount A q true δ N) (sideCount A q false δ N)

noncomputable def bilateral (A : Set ℕ) (δ : ℝ) (N : ℕ) :=
  max (twoSigns A 2 δ N) (twoSigns A 3 δ N)

theorem monotone (A : Set ℕ) (δ : ℝ) : Monotone (bilateral A δ) := by
  intro a b ab
  apply max_le_max <;> apply min_le_min <;> exact monotone_count _ ab

private theorem below_min (v k a b : ℕ) (x : v≤k*a) (y : v≤k*b) : v≤k*min a b := by
  rcases le_total a b with le|le
  · simpa only [min_eq_left le] using x
  · simpa only [min_eq_right le] using y

theorem transfer (P : ℕ) (pp : 0<P) :
    ∃H : ℕ,∃δ : ℝ,0<H ∧ 0<δ ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,H≤v →
      v≤P*count A v → v≤2*H^2*bilateral A δ (4*H*v) := by
  obtain ⟨H,δ,hp,δp,all⟩ := same_prime P pp
  refine ⟨H,δ,hp,δp,?_⟩
  intro A B3 v hv dense
  obtain ⟨q,choice,up,down⟩ := all A B3 v hv dense
  let N := 4*H*v
  have m : v≤2*H^2*twoSigns A q δ N := below_min _ _ _ _ up down
  have b : twoSigns A q δ N≤bilateral A δ N := by
    rcases choice with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact m.trans (Nat.mul_le_mul_left _ b)

/-- A rate involving two minima and one maximum suffices: both orientations
must recur at the same prime to maintain a positive counting limsup. -/
theorem full_zero (A : Set ℕ) (B3 : NtupleCondition A 3)
    (thin : ∀δ : ℝ,0<δ → Tendsto (fraction (bilateral A δ)) atTop (𝓝 0)) :
    Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  apply CubicCountInterpolation.full_zero_of_cube
  apply TwoDilationStatistical.cube_zero_of_integer
  intro P pp
  obtain ⟨H,δ,hp,δp,all⟩ := transfer P pp
  exact eventually_low_count (count A) (bilateral A δ) P (2*H^2) (4*H) H
    (Nat.mul_pos (by decide) (Nat.pow_pos hp)) (Nat.mul_pos (by decide) hp)
    (all A B3) (thin δ δp)

/-- Exact original liminf under arbitrarily small lower bilateral frequency
at each threshold. The rare orientation can vary by prime and by cutoff. -/
theorem liminf_zero (A : Set ℕ) (B3 : NtupleCondition A 3)
    (thin : ∀δ : ℝ,0<δ → LowerZeroCount (bilateral A δ)) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  apply TwoDilationLowerDensity.liminf_of_low_cubes
  intro P n pp
  obtain ⟨H,δ,hp,δp,all⟩ := transfer P pp
  exact cofinal_low_count (count A) (bilateral A δ) (monotone A δ) P (2*H^2) (4*H) H
    (Nat.mul_pos (by decide) (Nat.pow_pos hp)) (Nat.mul_pos (by decide) hp)
    (all A B3) (thin δ δp) n

end Erdos41.BilateralCountingCriterion
#print axioms Erdos41.BilateralCountingCriterion.transfer
#print axioms Erdos41.BilateralCountingCriterion.full_zero
#print axioms Erdos41.BilateralCountingCriterion.liminf_zero
