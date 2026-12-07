import FleetHelpers.CappedFourthMoment

namespace FleetHelpers.IncomingPathMoment

open scoped BigOperators

theorem split_cross {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) (edge : ι → κ → ℝ) :
    (∑ i, x i * (∑ j, y j * (1 - edge i j))) +
      (∑ j, y j * (∑ i, x i * edge i j)) =
      (∑ i, x i) * (∑ j, y j) := by
  have reverseOrder : (∑ j, y j * (∑ i, x i * edge i j)) =
      ∑ i, ∑ j, y j * (x i * edge i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [reverseOrder, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem weight_marginals {ι : Type*} [Fintype ι] (p r m incoming : ι → ℝ)
    (h : ∀ i, 8 * m i = 6 * incoming i - 3 * (r i)^2) :
    8 * (∑ i, p i * r i * m i) =
      6 * (∑ i, (p i * r i) * incoming i) - 3 * (∑ i, p i * (r i)^3) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hi := congrArg (fun t : ℝ => p i * r i * t) (h i)
  dsimp only at hi
  nlinarith only [hi]

theorem residual_marginal_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a ra ma : ι → ℝ) (b rb mb : κ → ℝ) (edge : ι → κ → ℝ)
    (ha : ∀ i, 8 * ma i = 6 * (∑ j, b j * rb j * (1 - edge i j)) - 3 * (ra i)^2)
    (hb : ∀ j, 8 * mb j = 6 * (∑ i, a i * ra i * edge i j) - 3 * (rb j)^2) :
    8 * ((∑ i, a i * ra i * ma i) + (∑ j, b j * rb j * mb j)) =
      6 * ((∑ i, a i * ra i) * (∑ j, b j * rb j)) -
      3 * ((∑ i, a i * (ra i)^3) + (∑ j, b j * (rb j)^3)) := by
  have hA := weight_marginals a ra ma
    (fun i => ∑ j, b j * rb j * (1 - edge i j)) ha
  have hB := weight_marginals b rb mb
    (fun j => ∑ i, a i * ra i * edge i j) hb
  have hBoth := split_cross (fun i => a i * ra i) (fun j => b j * rb j) edge
  linarith only [hA,hB,hBoth]

theorem cover_from_incidence {ι : Type*} [Fintype ι]
    (cycle charge : ι → ι → ι → ι → ℝ) (face : ι → ι → ι → ℝ)
    (hcover : ∀ i j k l, cycle i j k l ≤ charge i j k l + charge j k l i +
      charge k l i j + charge l i j k)
    (hcap : ∀ i j k, (∑ l, charge i j k l) ≤ face i j k) :
    CappedFourthMoment.totalFour cycle ≤ 4 * (∑ i, ∑ j, ∑ k, face i j k) := by
  let f := CappedFourthMoment.rotateFour charge
  let g := CappedFourthMoment.rotateFour f
  let h := CappedFourthMoment.rotateFour g
  have hFour : CappedFourthMoment.totalFour cycle ≤ CappedFourthMoment.totalFour
      (fun i j k l => charge i j k l + f i j k l + g i j k l + h i j k l) := by
    unfold CappedFourthMoment.totalFour
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    apply Finset.sum_le_sum
    intro l _
    exact hcover i j k l
  have hAdd : CappedFourthMoment.totalFour
      (fun i j k l => charge i j k l + f i j k l + g i j k l + h i j k l) =
      CappedFourthMoment.totalFour charge + CappedFourthMoment.totalFour f +
      CappedFourthMoment.totalFour g + CappedFourthMoment.totalFour h := by
    simp only [CappedFourthMoment.totalFour, Finset.sum_add_distrib]
  have hf : CappedFourthMoment.totalFour f = CappedFourthMoment.totalFour charge :=
    CappedFourthMoment.totalFour_rotate charge
  have hg : CappedFourthMoment.totalFour g = CappedFourthMoment.totalFour f :=
    CappedFourthMoment.totalFour_rotate f
  have hh : CappedFourthMoment.totalFour h = CappedFourthMoment.totalFour g :=
    CappedFourthMoment.totalFour_rotate g
  have hCharge : CappedFourthMoment.totalFour charge ≤ ∑ i, ∑ j, ∑ k, face i j k := by
    unfold CappedFourthMoment.totalFour
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j _ => Finset.sum_le_sum (fun k _ => hcap i j k)))
  linarith only [hFour,hAdd,hf,hg,hh,hCharge]

theorem side_cover_masses (ZA ZB DA DB Mα Mβ : ℝ)
    (hTotal : Mα + Mβ = 2 * (ZA + ZB) - 3 * (DA + DB))
    (hFirst : 2 * Mα + Mβ = 6 * (ZB - DB) - 3 * DA) :
    Mα = 4 * ZB - 2 * ZA - 3 * DB ∧ Mβ = 4 * ZA - 2 * ZB - 3 * DA := by
  constructor <;> linarith only [hTotal,hFirst]

theorem moment_constraint (Z ZA ZB D cube marginal : ℝ)
    (hz : 0 ≤ Z) (hm : 0 ≤ marginal)
    (hIdentity : 8 * marginal = 6 * ZA * ZB - 3 * cube)
    (hCauchy : D^2 ≤ Z * cube) :
    D^2 ≤ 2 * Z * ZA * ZB := by
  have hCube : cube ≤ 2 * ZA * ZB := by linarith only [hm,hIdentity]
  have h := mul_le_mul_of_nonneg_left hCube hz
  nlinarith only [hCauchy,h]

end FleetHelpers.IncomingPathMoment
