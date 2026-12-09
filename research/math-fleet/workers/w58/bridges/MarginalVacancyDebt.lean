import MarkedReplacement

/-! The marginal and the one-sided centered covariance test on the
canonical rooted ordered empty-square flags. No positivity of an individual
directional marginal is needed. The positive total vacancy hypothesis is
only used to define its normalized mean. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers MathFleet.W58.RowReplacement
open MathFleet.W58.VacancyPrice MathFleet.W58.MultilinearRounding
open MathFleet.W58.ReplacementEdgePolynomial MathFleet.W58.ReplacementVacancies
open MathFleet.W58.MarkedReplacement

namespace MathFleet.W58.MarginalVacancyDebt

variable {n : ℕ}

noncomputable def marginalPart (G : SimpleGraph (Cube n)) (g : Fin n → ℝ) : ℝ :=
  ((∑ q ∈ emptyFlags G, (g q.2.1 + g q.2.2)) /
    ((2 : ℝ)^n * ((n : ℝ)*n))) / 2

noncomputable def vacancyMean (G : SimpleGraph (Cube n)) (g : Fin n → ℝ) : ℝ :=
  marginalPart G g / vacancy G

private theorem selector_pair' (G : SimpleGraph (Cube n)) (x : Fin n → ℝ) :
    selector G x = ∑ q ∈ emptyFlags G, x q.2.1 * x q.2.2 := by
  unfold selector
  apply Finset.sum_congr rfl
  intro q hq
  have hij : q.2.1 ≠ q.2.2 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).2
  simp [hij]

/-- Exact centered second moment, with the two endpoints of each
rooted ordered vacancy flag averaged in the marginal. -/
theorem vacancyPart_center (G : SimpleGraph (Cube n)) (g : Fin n → ℝ) (c : ℝ) :
    vacancyPart G (fun i => g i - c) =
      vacancyPart G g - 2*c*marginalPart G g + c^2*vacancy G := by
  have hs : selector G (fun i => g i - c) =
      selector G g - c * (∑ q ∈ emptyFlags G, (g q.2.1 + g q.2.2)) +
        c^2 * ((emptyFlags G).card : ℝ) := by
    calc
      selector G (fun i => g i - c) =
          ∑ q ∈ emptyFlags G,
            (g q.2.1 * g q.2.2 - c*(g q.2.1 + g q.2.2) + c^2) := by
        rw [selector_pair']
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [selector_pair', nsmul_eq_mul, mul_comm] <;> ring
  unfold vacancyPart marginalPart VacancyPrice.vacancy
  rw [hs, card_emptyFlags]
  ring

theorem marginalPart_bounds (hn : 2 ≤ n) (G : SimpleGraph (Cube n)) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    0 ≤ marginalPart G g ∧ marginalPart G g ≤ vacancy G := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < (2 : ℝ)^n * ((n : ℝ)*n) := by positivity
  have hs0 : 0 ≤ ∑ q ∈ emptyFlags G, (g q.2.1 + g q.2.2) := by
    exact Finset.sum_nonneg (fun q _ => add_nonneg (hg q.2.1).1 (hg q.2.2).1)
  have hs2 : (∑ q ∈ emptyFlags G, (g q.2.1 + g q.2.2)) ≤
      (∑ _q ∈ emptyFlags G, (2 : ℝ)) := by
    apply Finset.sum_le_sum
    intro q _
    linarith only [(hg q.2.1).2, (hg q.2.2).2]
  have hs2' : (∑ q ∈ emptyFlags G, (g q.2.1 + g q.2.2)) ≤
      2 * (EmptySquare.emptyCount G : ℝ) := by
    simpa [card_emptyFlags, nsmul_eq_mul, mul_comm] using hs2
  unfold marginalPart VacancyPrice.vacancy
  constructor
  · exact div_nonneg (div_nonneg hs0 hd.le) (by norm_num)
  · calc
      _ ≤ ((2 * (EmptySquare.emptyCount G : ℝ)) /
          ((2 : ℝ)^n * ((n : ℝ)*n))) / 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs2' hd.le) (by norm_num)
      _ = _ := by ring

theorem vacancyMean_bounds (hn : 2 ≤ n) (G : SimpleGraph (Cube n)) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (hv : 0 < vacancy G) :
    0 ≤ vacancyMean G g ∧ vacancyMean G g ≤ 1 := by
  have h := marginalPart_bounds hn G g hg
  unfold vacancyMean
  exact ⟨div_nonneg h.1 hv.le, (div_le_one hv).mpr h.2⟩

/-- One-sided marks need no extra factor of two on centering: if every
actual deterministic replacement obeys a price cap, its true centered
vacancy quadratic has the sharp half-retention debt coefficient four. -/
theorem one_sided_covariance_debt (hn : 2 ≤ n) (G : SimpleGraph (Cube n))
    (price B : ℝ) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hv : 0 < vacancy G)
    (cap : ∀ S : Finset (Fin n),
      excess (graph G S) - price * vacancy (graph G S) ≤ B) :
    -(4 * (B - (edgePart G (fun _ => 1/2) - price * vacancyPart G (fun _ => 1/2)))) ≤
      price * (vacancyPart G g - (vacancyMean G g)^2 * vacancy G) := by
  let c := vacancyMean G g
  have hc : 0 ≤ c ∧ c ≤ 1 := vacancyMean_bounds hn G g hg hv
  have hb : ∀ i, |g i - c| ≤ 1 := by
    intro i
    apply abs_le.mpr
    constructor <;> linarith only [(hg i).1, (hg i).2, hc.1, hc.2]
  have he : marginalPart G g = c * vacancy G := by
    dsimp [c, vacancyMean]
    exact (div_mul_cancel₀ (marginalPart G g) hv.ne').symm
  have hcenter : vacancyPart G (fun i => g i - c) =
      vacancyPart G g - c^2 * vacancy G := by
    rw [vacancyPart_center, he]
    ring
  have h := marked_covariance_budget hn G price B (1/2) (by norm_num) (by norm_num)
    (fun i => g i - c) hb cap
  rw [hcenter] at h
  change -(4 * (B - (edgePart G (fun _ => 1/2) - price * vacancyPart G (fun _ => 1/2)))) ≤
    price * (vacancyPart G g - c^2 * vacancy G)
  nlinarith only [h]

#print axioms vacancyPart_center
#print axioms marginalPart_bounds
#print axioms vacancyMean_bounds
#print axioms one_sided_covariance_debt

end MathFleet.W58.MarginalVacancyDebt
