import TwoWeightCuts
import PairedRounding
import CutTransport

namespace W160TwoWeight

open W160VegaRounding

/-- Every actual weighting admits an extreme half whose *paired* energy is
bounded by the best nominal cut plus the total variation distance. -/
theorem paired_mask_near_reference (k : Bool) (w : V → ℝ) (a b : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1/8) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ x ∈ I, w x) ≤ 1/2 ∧
      1/2 - (∑ x ∈ I, w x) ≤ w j ∧
      energy (choose w I j) + energy (fun x => w x - choose w I j x) ≤
        4*cost k a b + (1 - ∑ x, min (cap a b x) (w x)) -
          (1 - ∑ x, min (cap a b x) (w x))^2/2 := by
  obtain ⟨u,v,hu,hv,hum,hvm,_,hsum,he⟩ := reference_split k a b ha hb hab
  obtain ⟨s,hs,hm,henergy⟩ := W160CutTransport.transport adj w u v hw hu hv hn hum hvm
  change energy s + energy (fun x => w x - s x) ≤
    energy u + energy v + (1 - ∑ x, min (u x+v x) (w x)) -
      (1 - ∑ x, min (u x+v x) (w x))^2/2 at henergy
  simp only [hsum,he] at henergy
  obtain ⟨I,j,hj,hI,hcap,hq⟩ := W160PairedRounding.paired_half_to_mask G w s hs hm
  change energy (choose w I j) + energy (fun x => w x - choose w I j x) ≤
    energy s + energy (fun x => w x - s x) at hq
  exact ⟨I,j,hj,hI,hcap,hq.trans henergy⟩

/-- The strict paired obstruction from the registered H2 forces the actual
weight profile farther than 1/57 in total variation from *every* normalized
two-weight reference with heavy core. -/
theorem obstruction_separation (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1)
    (hobs : ∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1/2 → 1/2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25*(energy (choose w I j) + energy (fun x => w x-choose w I j x)))
    (a b : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (hab : a+b=1/8) :
    1/57 < 1 - ∑ x, min (cap a b x) (w x) := by
  obtain ⟨I,j,hj,hI,hcap,he⟩ := paired_mask_near_reference true w a b hw hn (hb.trans hba) hb hab
  have hp := hobs I j hj hI hcap
  have hcost : 4 * cost true a b ≤ 1/16 := by
    change 4 * (a^2 + a*b + 2*b^2) ≤ 1/16
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hba),
      show (a+b)^2=(1/8:ℝ)^2 by rw [hab]]
  let D : ℝ := 1 - ∑ x, min (cap a b x) (w x)
  change energy (choose w I j) + energy (fun x => w x-choose w I j x) ≤ 4*cost true a b + D - D^2/2 at he
  change 1/57 < D
  by_contra! h
  have h1 : D ≤ 1/57 := h
  have h2 := mul_nonneg (sub_nonneg.mpr h1) (show (0 : ℝ) ≤ 2 - D - 1/57 by linarith)
  nlinarith

end W160TwoWeight
