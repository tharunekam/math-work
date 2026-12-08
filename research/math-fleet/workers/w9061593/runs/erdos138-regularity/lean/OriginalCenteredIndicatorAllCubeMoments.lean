import OriginalCenteredBitCube
import OriginalAllCubeDirectionCollisions

open Finset
open scoped BigOperators Classical

namespace E138Regularity.GowersIndicatorTransfer

/-- The single original centered Bernoulli bit is bounded by one at every site. -/
theorem bounded_centered_bit (δ : ℝ) (nonneg : 0 ≤ δ) (unit : δ ≤ 1) (b : Bool) :
    |sampledBit b - δ| ≤ 1 := by
  cases b <;> apply abs_le.mpr <;> simp only [sampledBit,if_false,if_true,zero_sub] <;>
    constructor <;> linarith only [nonneg,unit]

/-- Average all physical cube tests before selecting the single outcome. Even where the corner
map fails to be injective, the genuine product remains bounded. The error is charged only to
those actual tests, with all quantities written as exact finite sums. -/
theorem centered_indicator_all_test_moment {X T K : Type*} [Fintype X] [DecidableEq X]
    [Fintype T] [Fintype K] (F : X → ℝ) (bounded : ∀ x, |F x| ≤ 1)
    (δ : ℝ) (dn : 0 ≤ δ) (du : δ ≤ 1) (vertex : T → K → X) :
    (∑ t : T, ∏ j : K, ((F (vertex t j)+1)/2-δ)) -
        2*((Finset.univ.filter fun t : T => ¬ Function.Injective (vertex t)).card : ℝ) ≤
      ∑ z : X → Bool, (∏ x, siteWeight (F x) (z x)) *
        ∑ t : T, ∏ j : K, (sampledBit (z (vertex t j))-δ) := by
  classical
  let weights (z : X → Bool) := ∏ x, siteWeight (F x) (z x)
  let sample (t : T) (z : X → Bool) := ∏ j : K, (sampledBit (z (vertex t j))-δ)
  let pure (t : T) := ∏ j : K, ((F (vertex t j)+1)/2-δ)
  let bad : Finset T := Finset.univ.filter fun t => ¬ Function.Injective (vertex t)
  have wpos (z : X → Bool) : 0 ≤ weights z := Finset.prod_nonneg fun x _ => site_weight_nonnegative (bounded x) _
  have total : ∑ z, weights z = 1 := original_indicator_weight_total F
  have testBound (v : K → ℝ) (hv : ∀ k, |v k| ≤ 1) : |∏ k, v k| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun k _ => abs_nonneg _) (fun k _ => hv k)
  have sampleLo (t : T) (z : X → Bool) : -1 ≤ sample t z :=
    (abs_le.mp (testBound _ fun j => bounded_centered_bit δ dn du _)).1
  have pureHi (t : T) : pure t ≤ 1 := by
    apply (le_abs_self _).trans
    apply testBound
    intro j
    obtain ⟨lo,hi⟩ := abs_le.mp (bounded (vertex t j))
    apply abs_le.mpr
    constructor <;> linarith only [lo,hi,dn,du]
  have expectedLo (t : T) : -1 ≤ ∑ z, weights z * sample t z := calc
    _ = ∑ z, weights z * (-1) := by rw [← Finset.sum_mul,total]; norm_num
    _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sampleLo t z) (wpos z)
  have point (t : T) :
      pure t - (if t ∈ bad then 2 else 0) ≤ ∑ z, weights z * sample t z := by
    by_cases injective : Function.Injective (vertex t)
    · have outside : t ∉ bad := fun hh => (Finset.mem_filter.mp hh).2 injective
      rw [if_neg outside,sub_zero]
      exact (actual_injective_centered_indicator_moment F δ (vertex t) injective).symm.le
    · have inside : t ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,injective⟩
      rw [if_pos inside]
      linarith only [pureHi t,expectedLo t]
  have aggregated := Finset.sum_le_sum (s := Finset.univ) (fun t _ => point t)
  rw [Finset.sum_sub_distrib,Finset.sum_comm] at aggregated
  have cost : (∑ t : T, if t ∈ bad then (2:ℝ) else 0) = 2*(bad.card:ℝ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [cost] at aggregated
  change (∑ t : T, pure t) - 2*(bad.card:ℝ) ≤ ∑ z, weights z * ∑ t, sample t z
  simpa only [Finset.mul_sum] using aggregated

end E138Regularity.GowersIndicatorTransfer
