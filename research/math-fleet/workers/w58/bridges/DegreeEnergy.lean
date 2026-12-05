import CofinalBalance
import ReplacementBound

/-! A single price on the mean square of the normalized centered vertex
degree gives a criterion for the original statement without any face counts
in its hypothesis. -/

open Filter Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.DegreeEnergy

open MathFleet.W58.EmptySquare
open MathFleet.W58.VacancyPrice

noncomputable def energy {n : ℕ} (G : SimpleGraph (Fin n → Bool)) : ℝ :=
  (∑ v : Fin n → Bool, (2 * (G.degree v : ℝ) - (n : ℝ)) ^ 2) /
    ((2 : ℝ)^n * ((n : ℝ)*n))

theorem energy_nonneg {n : ℕ} (G : SimpleGraph (Fin n → Bool)) : 0 ≤ energy G := by
  unfold energy
  positivity

theorem energy_le_vacancy {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n → Bool))
    (hG : G ≤ hypercube n) (hf : ¬ cycleGraph 4 ⊑ G) :
    energy G ≤ vacancy G + 1/(n : ℝ) := by
  have moment : (∑ v : Fin n → Bool, (2*(G.degree v : ℝ)-(n : ℝ))^2) =
      (2 : ℝ)^n*n + (emptyCount G : ℝ) - (oppositeCount G : ℝ) := by
    exact_mod_cast signed_degree_moment G hG hf
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (2 : ℝ)^n * ((n : ℝ)*n) := by positivity
  have hsplit : ((2 : ℝ)^n*n) / ((2 : ℝ)^n*((n : ℝ)*n)) = 1/(n : ℝ) := by
    apply (div_eq_div_iff hden.ne' hn'.ne').mpr
    ring
  unfold energy vacancy
  rw [moment, ← hsplit, ← add_div]
  apply (div_le_div_iff_of_pos_right hden).mpr
  have ho : 0 ≤ (oppositeCount G : ℝ) := by positivity
  linarith only [ho]

def Cap (price : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n → Bool),
    G ≤ hypercube n → (¬ cycleGraph 4 ⊑ G) → excess G - price * energy G ≤ b

theorem vacancyCap_of_energyCap (price : ℝ) (hp : 0 ≤ price) (h : Cap price) :
    VacancyPrice.Cap price := by
  intro b hb
  obtain ⟨N, hN⟩ := exists_nat_gt (2*price/b)
  filter_upwards [h (b/2) (by linarith), eventually_ge_atTop (max N 1)] with n he hdim
  intro G hG hf
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hdim)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdim' : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hdim
  have hscale : price/(n : ℝ) ≤ b/2 := by
    apply (div_le_iff₀ hn').mpr
    have hlarge := (div_lt_iff₀ hb).mp (hN.trans_le hdim')
    nlinarith only [hlarge]
  have hmoment := mul_le_mul_of_nonneg_left (energy_le_vacancy hn G hG hf) hp
  rw [mul_add, mul_one_div] at hmoment
  linarith only [he G hG hf, hmoment, hscale]

theorem root_iff_energyCap (price : ℝ) (hp : 0 ≤ price) :
    (type_of% @Erdos86.erdos_86) ↔ Cap price := by
  constructor
  · intro root b hb
    filter_upwards [cap_of_root 0 (by norm_num) root b hb] with n h
    intro G hG hf
    have h0 : excess G ≤ b := by simpa only [zero_mul, sub_zero] using h G hG hf
    exact (sub_le_self _ (mul_nonneg hp (energy_nonneg G))).trans h0
  · intro h
    exact (root_iff_cap price hp).mpr (vacancyCap_of_energyCap price hp h)

end MathFleet.W58.DegreeEnergy

#print axioms MathFleet.W58.DegreeEnergy.energy_le_vacancy
#print axioms MathFleet.W58.DegreeEnergy.root_iff_energyCap
