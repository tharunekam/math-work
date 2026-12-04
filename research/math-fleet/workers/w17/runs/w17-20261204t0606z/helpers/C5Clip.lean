import Mathlib

namespace MathFleetC5Clip

abbrev V := Fin 5

theorem sum_fin5 (f : V → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset V) = {0, 1, 2, 3, 4} := by decide
  norm_num [hu, Fin.ext_iff] <;> ring

noncomputable def pairSlack (y : V → ℝ) (i : V) : ℝ :=
  2 / 5 - y i - y (i + 2)

theorem pair_slack_nonneg (y : V → ℝ)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i : V) :
    0 ≤ pairSlack y i := by
  unfold pairSlack
  linarith only [hind i]

theorem pair_slack_sum (y : V → ℝ) (e : ℝ) (hsum : (∑ i, y i) = 1 - e) :
    (∑ i, pairSlack y i) = 2 * e := by
  rw [sum_fin5] at hsum ⊢
  change (2 / 5 - y 0 - y 2) + (2 / 5 - y 1 - y 3) +
    (2 / 5 - y 2 - y 4) + (2 / 5 - y 3 - y 0) +
    (2 / 5 - y 4 - y 1) = 2 * e
  linarith only [hsum]

theorem class_mass_shift (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (i : V) :
    y i - 1 / 5 = pairSlack y (i + 1) + pairSlack y (i + 2) - e := by
  rw [sum_fin5] at hsum
  fin_cases i
  · change y 0 - 1 / 5 = (2 / 5 - y 1 - y 3) + (2 / 5 - y 2 - y 4) - e
    linarith only [hsum]
  · change y 1 - 1 / 5 = (2 / 5 - y 2 - y 4) + (2 / 5 - y 3 - y 0) - e
    linarith only [hsum]
  · change y 2 - 1 / 5 = (2 / 5 - y 3 - y 0) + (2 / 5 - y 4 - y 1) - e
    linarith only [hsum]
  · change y 3 - 1 / 5 = (2 / 5 - y 4 - y 1) + (2 / 5 - y 0 - y 2) - e
    linarith only [hsum]
  · change y 4 - 1 / 5 = (2 / 5 - y 0 - y 2) + (2 / 5 - y 1 - y 3) - e
    linarith only [hsum]

theorem class_mass_clip (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i : V) :
    |y i - 1 / 5| ≤ e := by
  have h0 : y 0 + y 2 ≤ 2 / 5 := hind 0
  have h1 : y 1 + y 3 ≤ 2 / 5 := hind 1
  have h2 : y 2 + y 4 ≤ 2 / 5 := hind 2
  have h3 : y 3 + y 0 ≤ 2 / 5 := hind 3
  have h4 : y 4 + y 1 ≤ 2 / 5 := hind 4
  rw [sum_fin5] at hsum
  fin_cases i
  · change |y 0 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 1 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 2 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 3 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 4 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]

theorem product_remainder (x y a b u v : ℝ)
    (hx : |x - a| ≤ u) (hy : |y - b| ≤ v) :
    |x * y - a * b - a * (y - b) - b * (x - a)| ≤ u * v := by
  have h : x * y - a * b - a * (y - b) - b * (x - a) = (x - a) * (y - b) := by ring
  rw [h, abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)

theorem class_pair_remainder (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i j : V) :
    |y i * y j - 1 / 25 - ((y i - 1 / 5) + (y j - 1 / 5)) / 5| ≤ e ^ 2 := by
  have hb := product_remainder (y i) (y j) (1 / 5) (1 / 5) e e
    (class_mass_clip y e hsum hind i) (class_mass_clip y e hsum hind j)
  convert hb using 1 <;> ring_nf

theorem bad_class_remainder (y : V → ℝ) (e b : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (hb : 0 ≤ b) (i : V) :
    |b * y i - b / 5| ≤ b * e := by
  have h : b * y i - b / 5 = b * (y i - 1 / 5) := by ring
  rw [h, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (class_mass_clip y e hsum hind i) hb

theorem sum_bad_class_remainder {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) (e : ℝ) (hsumBad : (∑ j, b j) = e)
    (y : V → ℝ) (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (f : ι → V) :
    (∑ j, |b j * y (f j) - b j / 5|) ≤ e ^ 2 := by
  calc
    _ ≤ ∑ j, b j * e :=
      Finset.sum_le_sum (fun j _ => bad_class_remainder y e (b j) hsum hind (hb j) (f j))
    _ = e ^ 2 := by rw [← Finset.sum_mul, hsumBad]; ring

end MathFleetC5Clip


namespace MathFleetC5Clip

noncomputable def pairMass (y : V → ℝ) (i : V) : ℝ := y i + y (i + 2)

noncomputable def endpointMass (y : V → ℝ) (i : V) (b : Bool) : ℝ :=
  match b with
  | false => y (i + 2)
  | true => y i

noncomputable def mean10 (f : V → Bool → ℝ) : ℝ :=
  (∑ i, (f i false + f i true)) / 10

theorem mean10_mono (f g : V → Bool → ℝ) (hle : ∀ i b, f i b ≤ g i b) :
    mean10 f ≤ mean10 g := by
  unfold mean10
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum (fun i _ => add_le_add (hle i false) (hle i true))

theorem mean10_affine (base z zp : V → Bool → ℝ) (a b c : ℝ) :
    mean10 (fun i k => base i k - a * z i k + b * zp i k + c) =
      mean10 base - a * mean10 z + b * mean10 zp + c := by
  unfold mean10
  simp only [sum_fin5]
  ring

theorem ten_base_mean (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e) :
    mean10 (fun i b => 2 * (1 / 2 - pairMass y i) * endpointMass y i b) =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 := by
  have hsl := pair_slack_sum y e hsum
  have hterm (i : V) :
      2 * (1 / 2 - pairMass y i) * endpointMass y i false +
        2 * (1 / 2 - pairMass y i) * endpointMass y i true =
          2 * (1 / 25 + (3 / 10) * pairSlack y i - (pairSlack y i) ^ 2) := by
    unfold pairMass endpointMass pairSlack
    ring
  unfold mean10
  simp only [hterm, sum_fin5] at hsl ⊢
  nlinarith only [hsl]

theorem ten_witness_feasible (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 3 * e + 2 * tau ≤ 2 / 25)
    (i j : V) (z pivot : ℝ) (hz0 : 0 ≤ z) (hze : z ≤ e)
    (hpivot : y j - tau ≤ pivot) :
    0 ≤ 1 / 2 - pairMass y i - z ∧ 1 / 2 - pairMass y i - z ≤ pivot := by
  have hi := (abs_le.mp (class_mass_clip y e hsum hind i)).1
  have h2 := (abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1
  have hj := (abs_le.mp (class_mass_clip y e hsum hind j)).1
  unfold pairMass
  constructor
  · linarith only [hind i, hze, he, htau, hsmall]
  · linarith only [hi, h2, hj, hpivot, hz0, he, htau, hsmall]

theorem ten_cost_mean_upper (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hemax : e ≤ 1 / 5)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    mean10 cost ≤ 1 / 25 + e * (3 * e + 2 * tau - 2 / 25) := by
  let base : V → Bool → ℝ := fun i b =>
    2 * (1 / 2 - pairMass y i) * endpointMass y i b
  have hpoint (i : V) (b : Bool) : cost i b ≤
      base i b - (2 / 5 - 2 * e) * z i b +
        (2 * (1 / 10 + 2 * e)) * zp i b + (2 * tau * e + e ^ 2) := by
    have hlo : 1 / 5 - e ≤ endpointMass y i b := by
      cases b with
      | false =>
        change 1 / 5 - e ≤ y (i + 2)
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1]
      | true =>
        change 1 / 5 - e ≤ y i
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind i)).1]
    have hzy := mul_nonneg (hz0 i b) (sub_nonneg.mpr hlo)
    have htz := mul_nonneg htau (sub_nonneg.mpr (hze i b))
    have hsquare := mul_nonneg (sub_nonneg.mpr (hze i b)) (add_nonneg he (hz0 i b))
    dsimp [base]
    nlinarith only [hcost i b, hzy, htz, hsquare]
  have havg := mean10_mono cost _ hpoint
  rw [mean10_affine] at havg
  have hbase : mean10 base =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 :=
    ten_base_mean y e hsum
  rw [hbase] at havg
  have hslack : 0 ≤ ∑ i, (pairSlack y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have ha : 0 ≤ (2 : ℝ) / 5 - 2 * e := by linarith only [hemax]
  have hb : 0 ≤ 2 * ((1 : ℝ) / 10 + 2 * e) := by linarith only [he]
  have hmz := mul_le_mul_of_nonneg_left hmeanZ ha
  have hmp := mul_le_mul_of_nonneg_left hmeanP hb
  nlinarith only [havg, hslack, hmz, hmp]

theorem exists_ten_cost_le (cost : V → Bool → ℝ) (t : ℝ)
    (hmean : mean10 cost ≤ t) : ∃ i b, cost i b ≤ t := by
  by_contra h
  push_neg at h
  unfold mean10 at hmean
  rw [sum_fin5] at hmean
  linarith only [hmean, h 0 false, h 0 true, h 1 false, h 1 true,
    h 2 false, h 2 true, h 3 false, h 3 true, h 4 false, h 4 true]

theorem ten_witness_sparse (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 3 * e + 2 * tau ≤ 2 / 25)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    ∃ i b, cost i b ≤ 1 / 25 := by
  have hemax : e ≤ 1 / 5 := by linarith only [hsmall, htau]
  have h := ten_cost_mean_upper y e tau hsum hind he htau hemax
    z zp cost hz0 hze hmeanZ hmeanP hcost
  have hprod := mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr hsmall)
  apply exists_ten_cost_le cost
  nlinarith only [h, hprod]

end MathFleetC5Clip


namespace MathFleetC5Clip

theorem ten_witness_feasible_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 13 * e + 6 * tau ≤ 2 / 5)
    (i j : V) (z pivot : ℝ) (hz0 : 0 ≤ z) (hze : z ≤ e)
    (hpivot : y j - tau ≤ pivot) :
    0 ≤ 1 / 2 - pairMass y i - z ∧ 1 / 2 - pairMass y i - z ≤ pivot := by
  have hi := (abs_le.mp (class_mass_clip y e hsum hind i)).1
  have h2 := (abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1
  have hj := (abs_le.mp (class_mass_clip y e hsum hind j)).1
  unfold pairMass
  constructor
  · linarith only [hind i, hze, he, htau, hsmall]
  · linarith only [hi, h2, hj, hpivot, hz0, he, htau, hsmall]

theorem ten_cost_mean_upper_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (hprice : 0 ≤ (2 : ℝ) / 5 - 3 * e - 2 * tau)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    mean10 cost ≤ 1 / 25 + e * (13 * e / 5 + 6 * tau / 5 - 2 / 25) := by
  let base : V → Bool → ℝ := fun i b =>
    2 * (1 / 2 - pairMass y i) * endpointMass y i b
  have hpoint (i : V) (b : Bool) : cost i b ≤
      base i b - (2 / 5 - 3 * e - 2 * tau) * z i b +
        (2 * (1 / 10 + 2 * e)) * zp i b + 0 := by
    have hlo : 1 / 5 - e ≤ endpointMass y i b := by
      cases b with
      | false =>
        change 1 / 5 - e ≤ y (i + 2)
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1]
      | true =>
        change 1 / 5 - e ≤ y i
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind i)).1]
    have hzy := mul_nonneg (hz0 i b) (sub_nonneg.mpr hlo)
    have hsquare := mul_nonneg (sub_nonneg.mpr (hze i b)) (hz0 i b)
    dsimp [base]
    nlinarith only [hcost i b, hzy, hsquare]
  have havg := mean10_mono cost _ hpoint
  rw [mean10_affine] at havg
  have hbase : mean10 base =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 :=
    ten_base_mean y e hsum
  rw [hbase] at havg
  have hslack : 0 ≤ ∑ i, (pairSlack y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hb : 0 ≤ 2 * ((1 : ℝ) / 10 + 2 * e) := by linarith only [he]
  have hmz := mul_le_mul_of_nonneg_left hmeanZ hprice
  have hmp := mul_le_mul_of_nonneg_left hmeanP hb
  nlinarith only [havg, hslack, hmz, hmp]

theorem ten_witness_sparse_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 13 * e + 6 * tau ≤ 2 / 5)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    ∃ i b, cost i b ≤ 1 / 25 := by
  have hprice : 0 ≤ (2 : ℝ) / 5 - 3 * e - 2 * tau := by linarith only [hsmall, he, htau]
  have h := ten_cost_mean_upper_sharp y e tau hsum hind he hprice
    z zp cost hz0 hze hmeanZ hmeanP hcost
  have hsmall' : 13 * e / 5 + 6 * tau / 5 - 2 / 25 ≤ 0 := by linarith only [hsmall]
  have hprod := mul_nonpos_of_nonneg_of_nonpos he hsmall'
  apply exists_ten_cost_le cost
  nlinarith only [h, hprod]

end MathFleetC5Clip
