import EmptySquare
import RowContraction

/-! Canonical formulation of the fixed vacancy-price route. Vacancies are
normalized by all rooted ordered axis pairs, including the diagonal. For
positive dimensions this multiplies the usual geometric vacancy fraction
by (n-1)/n. -/

open Filter Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.VacancyPrice
open MathFleet.W58.EmptySquare

noncomputable def excess {n : ℕ} (G : SimpleGraph (Fin n → Bool)) : ℝ :=
  (G.edgeSet.ncard : ℝ) / ((n : ℝ)*2^(n-1 : ℕ)) - 1/2

noncomputable def vacancy {n : ℕ} (G : SimpleGraph (Fin n → Bool)) : ℝ :=
  (emptyCount G : ℝ) / ((2 : ℝ)^n*((n : ℝ)*n))

theorem vacancy_le_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n → Bool)) :
    vacancy G ≤ 1 := by
  have bound : emptyCount G ≤ 2^n*(n*n) := by
    calc
      emptyCount G ≤ Fintype.card ((Fin n → Bool) × Fin n × Fin n) := by
        unfold emptyCount
        exact Finset.card_le_univ _
      _ = _ := by simp [Fintype.card_pi]
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold vacancy
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast bound

/-- One fixed vacancy coefficient is used at every density precision. -/
def Cap (price : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n → Bool),
    G ≤ hypercube n → (¬cycleGraph 4 ⊑ G) → excess G - price*vacancy G ≤ b

/-- A finite assertion about the outcomes of row replacement. One actual
outcome has price at least the expected price. -/
def ReplacementBound (price : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n → Bool),
    G ≤ hypercube n → (¬cycleGraph 4 ⊑ G) → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ M : SimpleGraph (Fin n → Bool), M ≤ hypercube n ∧ (¬cycleGraph 4 ⊑ M) ∧
      t*excess G - price*t^2*vacancy G ≤ excess M - price*vacancy M

theorem root_of_cap (price : ℝ) (hprice : 0 ≤ price) (replacement : ReplacementBound price) (bound : Cap price) :
    type_of% @Erdos86.erdos_86 := by
  intro ε hε
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  let b := η^2/(8*(price+1))
  have hden : 0 < 8*(price+1) := by linarith
  have hb : 0 < b := div_pos (sq_pos_of_pos hη) hden
  filter_upwards [bound b hb, eventually_ge_atTop 2] with n hcap hn
  intro G hg hedge
  by_contra hf
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have countpos : 0 < (n : ℝ)*2^(n-1 : ℕ) := by positivity
  have low : 1/2 + ε ≤ (G.edgeSet.ncard : ℝ)/((n : ℝ)*2^(n-1 : ℕ)) := by
    apply (le_div_iff₀ countpos).mpr
    linarith only [hedge]
  have he : η ≤ excess G := by
    unfold excess
    linarith only [low, min_le_left ε (1 : ℝ)]
  have priced (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      t*η - price*t^2*vacancy G ≤ b := by
    obtain ⟨M, hm, hmfree, hp⟩ := replacement n hn G hg hf t ht ht1
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left he ht) _).trans
      (hp.trans (hcap M hm hmfree))
  have h := MathFleet.W58.RowContraction.excess_sq_of_price η (vacancy G) price b hη.le hη1
    (vacancy_le_one (by omega) G) hprice priced
  have hb' : b*(8*(price+1)) = η^2 := div_mul_cancel₀ _ hden.ne'
  nlinarith only [h, hb', sq_pos_of_pos hη]

theorem cap_of_root (price : ℝ) (hprice : 0 ≤ price) (root : type_of% @Erdos86.erdos_86) :
    Cap price := by
  intro b hb
  filter_upwards [root b hb, eventually_ge_atTop 1] with n hroot hn
  intro G hg hf
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have countpos : 0 < (n : ℝ)*2^(n-1 : ℕ) := by positivity
  have he : (G.edgeSet.ncard : ℝ) < (1/2+b)*n*2^(n-1 : ℕ) :=
    lt_of_not_ge (fun h => hf (hroot G hg h))
  have hd : (G.edgeSet.ncard : ℝ)/((n : ℝ)*2^(n-1 : ℕ)) < 1/2+b := by
    apply (div_lt_iff₀ countpos).mpr
    linarith only [he]
  have hv : 0 ≤ vacancy G := by unfold vacancy; positivity
  unfold excess
  linarith only [hd, mul_nonneg hprice hv]

theorem root_iff_cap_of_replacement (price : ℝ) (hprice : 0 ≤ price) (replacement : ReplacementBound price) :
    (type_of% @Erdos86.erdos_86) ↔ Cap price :=
  ⟨cap_of_root price hprice, root_of_cap price hprice replacement⟩

#print axioms vacancy_le_one
#print axioms root_iff_cap_of_replacement
end MathFleet.W58.VacancyPrice
