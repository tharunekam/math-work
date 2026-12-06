import RobustHalf
import Interpolation

/-! Stability for the cost of a single feasible half when arbitrary real
vertex capacities change. The ordered relation need not be symmetric. -/

namespace W160HalfStability
open scoped BigOperators
open W160RobustHalf

variable {V : Type*} [Fintype V]

/-- Total variation of two vertex capacity vectors. -/
noncomputable def variation (w v : V → ℝ) : ℝ := (∑ i, |w i - v i|) / 2

private theorem variation_symm (w v : V → ℝ) : variation v w = variation w v := by
  unfold variation
  congr 1
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm (v i) (w i)

private theorem loss_coordinate (w v t : ℝ) (ht : t ≤ w) :
    2 * (t - min t v) ≤ |w - v| + (w - v) := by
  by_cases hv : w ≤ v
  · rw [min_eq_left (ht.trans hv), abs_of_nonpos (sub_nonpos.mpr hv)]
    linarith
  · have h : v ≤ w := le_of_not_ge hv
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    by_cases htv : t ≤ v
    · rw [min_eq_left htv]
      linarith
    · rw [min_eq_right (le_of_not_ge htv)]
      linarith

private theorem loss_bound (w v t : V → ℝ) (htw : ∀ i, t i ≤ w i)
    (hw : (∑ i, w i) = 1) (hv : (∑ i, v i) = 1) (ht : (∑ i, t i) = 1/2) :
    1/2 - (∑ i, min (t i) (v i)) ≤ variation w v := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : V) _ => loss_coordinate (w i) (v i) (t i) (htw i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ht, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hw, hv] at h
  unfold variation
  linarith

/-- Transport this particular half to the new capacities. For
D = min (1/2) (variation w v), the possible increase in ordered cost is at
most D - D². -/
theorem transport_half (R : V → V → Prop) [DecidableRel R] (w v t : V → ℝ)
    (hcap : ∀ i, 0 ≤ t i ∧ t i ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : (∑ i, w i) = 1) (hv1 : (∑ i, v i) = 1) (ht1 : (∑ i, t i) = 1/2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ v i) ∧ (∑ i, s i) = 1/2 ∧
      energy R s ≤ energy R t + min (1/2) (variation w v) -
        (min (1/2) (variation w v))^2 := by
  let z (i : V) := min (t i) (v i)
  let a : ℝ := 1/2 - ∑ i, z i
  let D : ℝ := min (1/2) (variation w v)
  have hz (i : V) : 0 ≤ z i := le_min (hcap i).1 (hv i)
  have hzt (i : V) : z i ≤ t i := min_le_left _ _
  have hsum : (∑ i, z i) ≤ 1/2 :=
    (Finset.sum_le_sum fun i _ => hzt i).trans ht1.le
  obtain ⟨s, hs, hmass⟩ := fill_half v z hz (fun i => min_le_right _ _) hv1 hsum
  refine ⟨s, fun i => ⟨(hz i).trans (hs i).1, (hs i).2⟩, hmass, ?_⟩
  have haHalf : a ≤ 1/2 := by
    have hn : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz i
    dsimp only [a]
    linarith
  have haD : a ≤ D :=
    le_min haHalf (loss_bound w v t (fun i => (hcap i).2) hw1 hv1 ht1)
  have hD : D ≤ 1/2 := min_le_left _ _
  have product : 0 ≤ (D - a) * (1 - D - a) :=
    mul_nonneg (sub_nonneg.mpr haD) (by linarith)
  have inc := energy_increment R hz (fun i => (hs i).1)
  rw [hmass] at inc
  have mono := energy_mono R hz hzt
  change energy R s ≤ energy R t + D - D^2
  dsimp only [a] at product
  nlinarith

/-- The cost notation used by the ten-class interpolation packets is
definitionally the same ordered-edge cost. -/
theorem sparse_neighborhood (R : V → V → Prop) [DecidableRel R] (w v t : V → ℝ)
    (hcap : ∀ i, 0 ≤ t i ∧ t i ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : (∑ i, w i) = 1) (hv1 : (∑ i, v i) = 1) (ht1 : (∑ i, t i) = 1/2)
    (distance : (∑ i, |w i - v i|) ≤ 2 * (1/25 - W160Interpolation.edge R t t)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ v i) ∧ (∑ i, s i) = 1/2 ∧
      W160Interpolation.edge R s s ≤ 1/25 := by
  obtain ⟨s,hcap',hmass,hcost⟩ := transport_half R w v t hcap hv hw1 hv1 ht1
  refine ⟨s,hcap',hmass,?_⟩
  change energy R s ≤ 1/25
  change (∑ i, |w i - v i|) ≤ 2 * (1/25 - energy R t) at distance
  have hD := min_le_right (1/2 : ℝ) (variation w v)
  have hsquare := sq_nonneg (min (1/2 : ℝ) (variation w v))
  unfold variation at hD hcost hsquare
  linarith

/-- The real values of the ordered cost attained by feasible halves. -/
noncomputable def halfCosts (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) : Set ℝ :=
  {q | ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = 1/2 ∧ energy R t = q}

private theorem costs_nonempty (R : V → V → Prop) [DecidableRel R] (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : (∑ i, w i) = 1) : (halfCosts R w).Nonempty := by
  refine ⟨_, fun i => w i / 2, ?_, ?_, rfl⟩
  · intro i
    exact ⟨div_nonneg (hw i) (by norm_num), by linarith [hw i]⟩
  · rw [← Finset.sum_div, h1]

private theorem costs_bounded (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) :
    BddBelow (halfCosts R w) := by
  refine ⟨0, ?_⟩
  intro q hq
  obtain ⟨t, ht, _, rfl⟩ := hq
  unfold energy
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    by_cases h : R i j
    · simpa only [if_pos h] using mul_nonneg (ht i).1 (ht j).1
    · simp only [if_neg h, le_refl]

private theorem inf_transport (R : V → V → Prop) [DecidableRel R] (w v : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : (∑ i, w i) = 1) (hv1 : (∑ i, v i) = 1) :
    sInf (halfCosts R v) ≤ sInf (halfCosts R w) +
      (min (1/2) (variation w v) - (min (1/2) (variation w v))^2) := by
  let e : ℝ := min (1/2) (variation w v) - (min (1/2) (variation w v))^2
  have lower : sInf (halfCosts R v) - e ≤ sInf (halfCosts R w) := by
    apply le_csInf (costs_nonempty R w hw hw1)
    intro q hq
    obtain ⟨t, ht, hm, rfl⟩ := hq
    obtain ⟨s, hs, hmass, cost⟩ := transport_half R w v t ht hv hw1 hv1 hm
    have h : sInf (halfCosts R v) ≤ energy R s :=
      csInf_le (costs_bounded R v) ⟨s, hs, hmass, rfl⟩
    dsimp only [e]
    linarith
  change sInf (halfCosts R v) ≤ sInf (halfCosts R w) + e
  linarith

/-- The infimum of the ordered cost over all real feasible halves is one-half
Lipschitz in the ℓ¹ distance between normalized nonnegative capacity vectors. -/
theorem inf_lipschitz (R : V → V → Prop) [DecidableRel R] (w v : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : (∑ i, w i) = 1) (hv1 : (∑ i, v i) = 1) :
    |sInf (halfCosts R w) - sInf (halfCosts R v)| ≤ (∑ i, |w i - v i|) / 2 := by
  have h := inf_transport R w v hw hv hw1 hv1
  have h' := inf_transport R v w hv hw hv1 hw1
  rw [variation_symm w v] at h'
  have hD := min_le_right (1/2 : ℝ) (variation w v)
  have hsquare := sq_nonneg (min (1/2 : ℝ) (variation w v))
  change |sInf (halfCosts R w) - sInf (halfCosts R v)| ≤ variation w v
  apply abs_le.mpr
  constructor <;> linarith

end W160HalfStability
