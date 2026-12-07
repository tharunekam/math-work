import Mathlib

namespace FleetHelpers.CappedFourthMoment

open scoped BigOperators

theorem sum_product {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem weighted_variance {ι : Type*} [Fintype ι] (w u : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * (u i - u j) ^ 2) =
      2 * ((∑ i, w i) * (∑ i, w i * (u i) ^ 2) - (∑ i, w i * u i) ^ 2) := by
  have h : (∑ i, ∑ j, w i * w j * (u i - u j) ^ 2) =
      ∑ i, ∑ j, ((w i * (u i) ^ 2) * w j -
        (w i * u i) * (w j * u j) - (w i * u i) * (w j * u j) +
        w i * (w j * (u j) ^ 2)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← sum_product (fun i => w i * (u i) ^ 2) w,
    ← sum_product (fun i => w i * u i) (fun i => w i * u i),
    ← sum_product w (fun i => w i * (u i) ^ 2)] at h
  nlinarith only [h]

theorem weighted_cauchy {ι : Type*} [Fintype ι] (w u : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * u i) ^ 2 ≤ (∑ i, w i) * (∑ i, w i * (u i) ^ 2) := by
  have h : 0 ≤ ∑ i, ∑ j, w i * w j * (u i - u j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  rw [weighted_variance] at h
  linarith only [h]

theorem two_path_square_identity {ι : Type*} [Fintype ι] (w u : ι → ℝ)
    (x : ι → ι → ℝ) (hd : ∀ i j, x i j - x j i = u i - u j) :
    4 * (∑ i, ∑ j, w i * w j * (x i j * x j i)) =
      (∑ i, ∑ j, w i * w j * (x i j + x j i) ^ 2) -
      2 * ((∑ i, w i) * (∑ i, w i * (u i) ^ 2) - (∑ i, w i * u i) ^ 2) := by
  calc
    _ = ∑ i, ∑ j, w i * w j * ((x i j + x j i) ^ 2 - (u i - u j) ^ 2) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← hd i j]
      ring
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, weighted_variance]

noncomputable def outgoingMass {ι κ : Type*} [Fintype κ] (b : κ → ℝ) (edge : ι → κ → ℝ)
    (i : ι) : ℝ := ∑ j, b j * edge i j

noncomputable def twoPathMass {ι κ : Type*} [Fintype κ] (b : κ → ℝ) (edge : ι → κ → ℝ)
    (i k : ι) : ℝ := ∑ j, b j * edge i j * (1 - edge k j)

theorem two_path_difference {ι κ : Type*} [Fintype κ]
    (b : κ → ℝ) (edge : ι → κ → ℝ) (i k : ι) :
    twoPathMass b edge i k - twoPathMass b edge k i =
      outgoingMass b edge i - outgoingMass b edge k := by
  simp only [twoPathMass, outgoingMass, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem crossing_incidence_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (edge : ι → κ → ℝ) :
    (∑ i, ∑ k, a i * a k * twoPathMass b edge i k) =
      ∑ j, b j * ((∑ i, a i * edge i j) * (∑ k, a k * (1 - edge k j))) := by
  calc
    _ = ∑ i, ∑ k, ∑ j, a i * a k * (b j * edge i j * (1 - edge k j)) := by
      simp only [twoPathMass, Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ k, a i * a k * (b j * edge i j * (1 - edge k j)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, a i * a k * (b j * edge i j * (1 - edge k j)) :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [sum_product (fun i => a i * edge i j) (fun k => a k * (1 - edge k j))]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro k _
      ring

theorem symmetric_incidence_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (edge : ι → κ → ℝ) :
    (∑ i, ∑ k, a i * a k * (twoPathMass b edge i k + twoPathMass b edge k i)) =
      2 * (∑ j, b j * ((∑ i, a i * edge i j) * (∑ k, a k * (1 - edge k j)))) := by
  have h : (∑ i, ∑ k, a i * a k * twoPathMass b edge k i) =
      ∑ i, ∑ k, a i * a k * twoPathMass b edge i k := by
    calc
      _ = ∑ k, ∑ i, a i * a k * twoPathMass b edge k i := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h, crossing_incidence_sum]
  ring

theorem ordered_pair_cauchy {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (f : ι → ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, ∑ j, w i * w j * f i j) ^ 2 ≤
      (∑ i, w i) ^ 2 * (∑ i, ∑ j, w i * w j * (f i j) ^ 2) := by
  have h := weighted_cauchy (fun p : ι × ι => w p.1 * w p.2)
    (fun p => f p.1 p.2) (fun p => mul_nonneg (hw p.1) (hw p.2))
  simpa only [Fintype.sum_prod_type, ← sum_product w w, pow_two] using h

noncomputable def totalFour {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, f i j k l

def rotateFour {ι : Type*} (f : ι → ι → ι → ι → ℝ) (i j k l : ι) : ℝ :=
  f j k l i

theorem totalFour_rotate {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    totalFour (rotateFour f) = totalFour f := by
  unfold totalFour rotateFour
  calc
    _ = ∑ j, ∑ i, ∑ k, ∑ l, f j k l i := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, ∑ l, f j k l i := by
      refine Finset.sum_congr rfl ?_
      intro j _
      exact Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ l, ∑ i, f j k l i := by
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      exact Finset.sum_comm

theorem four_cycle_cover_capacity {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (edge : ι → ι → ℝ) (missing : ι → ι → ι → ℝ)
    (cycle : ι → ι → ι → ι → ℝ)
    (hm : ∀ i j k, 0 ≤ missing i j k)
    (hcap : ∀ k, (∑ l, p l * edge k l) ≤ 1)
    (hcover : ∀ i j k l, cycle i j k l ≤
      missing i j k * (p l * edge k l) + missing j k l * (p i * edge l i) +
      missing k l i * (p j * edge i j) + missing l i j * (p k * edge j k)) :
    totalFour cycle ≤ 4 * (∑ i, ∑ j, ∑ k, missing i j k) := by
  let f : ι → ι → ι → ι → ℝ := fun i j k l => missing i j k * (p l * edge k l)
  let g := rotateFour f
  let h := rotateFour g
  let t := rotateFour h
  have hfour : totalFour cycle ≤ totalFour (fun i j k l =>
      f i j k l + g i j k l + h i j k l + t i j k l) := by
    unfold totalFour
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    exact hcover i j k l
  have hadd : totalFour (fun i j k l => f i j k l + g i j k l + h i j k l + t i j k l) =
      totalFour f + totalFour g + totalFour h + totalFour t := by
    simp only [totalFour, Finset.sum_add_distrib]
  have h₁ : totalFour g = totalFour f := totalFour_rotate f
  have h₂ : totalFour h = totalFour g := totalFour_rotate g
  have h₃ : totalFour t = totalFour h := totalFour_rotate h
  have hone : totalFour f ≤ ∑ i, ∑ j, ∑ k, missing i j k := by
    unfold totalFour
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    change (∑ l, missing i j k * (p l * edge k l)) ≤ missing i j k
    rw [← Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hcap k) (hm i j k)
  linarith only [hfour, hadd, h₁, h₂, h₃, hone]

theorem pair_square (x y : ℝ) :
    (x + y) ^ 2 - (x - y) ^ 2 = 4 * x * y := by
  ring

theorem edge_mass_rearrange (A B Z ZA ZB : ℝ)
    (hedge : A * B = A + B - Z) (hz : Z = ZA + ZB) :
    (A - 1) * (B - ZB) = A * (1 - Z) + (A - 1) * ZA := by
  nlinarith only [hedge, congrArg (fun t : ℝ => A * t) hz, hz]

theorem row_bound (A Z ZA DA Q spread cross : ℝ)
    (hA : 0 < A) (hZ : Z ≤ 1)
    (hmass : A * (1 - Z) ≤ cross)
    (hcauchy : (2 * cross) ^ 2 ≤ A ^ 2 * spread)
    (hcount : 8 * Q = spread - 2 * A * DA + 2 * ZA ^ 2) :
    4 * (1 - Z) ^ 2 ≤ 8 * Q + 2 * A * DA - 2 * ZA ^ 2 := by
  have hbase : 0 ≤ A * (1 - Z) := mul_nonneg hA.le (sub_nonneg.mpr hZ)
  have hcross : 0 ≤ cross := hbase.trans hmass
  have hsquare := mul_nonneg (sub_nonneg.mpr hmass) (add_nonneg hcross hbase)
  have hscaled : A ^ 2 * (4 * (1 - Z) ^ 2) ≤ A ^ 2 * spread := by
    nlinarith only [hsquare, hcauchy]
  have hspread : 4 * (1 - Z) ^ 2 ≤ spread := by
    by_contra! h
    have hpos : 0 < A ^ 2 := by positivity
    have hbad := mul_lt_mul_of_pos_left h hpos
    linarith only [hscaled, hbad]
  linarith only [hspread, hcount]

theorem combine_sides (A B Z ZA ZB DA DB Q M : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcover : Q ≤ M)
    (hrow : 4 * (1 - Z) ^ 2 ≤ 8 * Q + 2 * A * DA - 2 * ZA ^ 2)
    (hcol : 4 * (1 - Z) ^ 2 ≤ 8 * Q + 2 * B * DB - 2 * ZB ^ 2) :
    4 * (A + B) * (1 - Z) ^ 2 +
        (3 * (A + B) - 2 * A * B) * (DA + DB) +
        2 * (B * ZA ^ 2 + A * ZB ^ 2) ≤
      (A + B) * (3 * (DA + DB) + 8 * M) := by
  have h₁ := mul_le_mul_of_nonneg_left hrow hB
  have h₂ := mul_le_mul_of_nonneg_left hcol hA
  have hmass : 0 ≤ 8 * (A + B) := by positivity
  have h₃ := mul_le_mul_of_nonneg_left hcover hmass
  nlinarith only [h₁, h₂, h₃]

theorem strict_bound (A B Z ZA ZB DA DB Q M : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hZ : 0 ≤ Z) (hhalf : 2 * Z < 1)
    (hDA : 0 ≤ DA) (hDB : 0 ≤ DB)
    (hedge : A * B = A + B - Z) (hcover : Q ≤ M)
    (hrow : 4 * (1 - Z) ^ 2 ≤ 8 * Q + 2 * A * DA - 2 * ZA ^ 2)
    (hcol : 4 * (1 - Z) ^ 2 ≤ 8 * Q + 2 * B * DB - 2 * ZB ^ 2) :
    1 < 3 * (DA + DB) + 8 * M := by
  have ha : 0 ≤ A := by linarith
  have hb : 0 ≤ B := by linarith
  have hmain := combine_sides A B Z ZA ZB DA DB Q M ha hb hcover hrow hcol
  have hL : 0 < A + B := by linarith
  have hc : 0 ≤ 3 * (A + B) - 2 * A * B := by nlinarith only [hedge, hZ, ha, hb]
  have hD := mul_nonneg hc (add_nonneg hDA hDB)
  have hs : 0 ≤ 2 * (B * ZA ^ 2 + A * ZB ^ 2) := by positivity
  have hx : 0 < 1 - 2 * Z := by linarith
  have hy : 0 < 3 - 2 * Z := by linarith
  have hgap : 0 < 4 * (1 - Z) ^ 2 - 1 := by nlinarith only [mul_pos hx hy]
  have hincrease := mul_pos hL hgap
  by_contra! h
  have hupper := mul_le_mul_of_nonneg_left h hL.le
  nlinarith only [hmain, hD, hs, hincrease, hupper]

end FleetHelpers.CappedFourthMoment
