import PairPaddingIterate

/-! A uniform fixed-price bound restricted to any positive normalized
vertex-degree band is already sufficient for the original cube problem. -/

open Filter SimpleGraph
open scoped Classical
open MathFleet.W58.PairPaddingIterate
open MathFleet.W58.VacancyPrice

namespace MathFleet.W58.DegreeBandCriterion

/-- Uniform eventual price bound on graphs whose centered degrees lie in the band. -/
def BandCap (η price : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n → Bool),
    G ≤ hypercube n → (¬ cycleGraph 4 ⊑ G) → Band η G →
      excess G - price * vacancy G ≤ b

private theorem recover_excess {e v l price ε : ℝ}
    (hl : 0 < l) (hp : 0 ≤ price) (hv : v ≤ 1) (hprice : 2*price < l*ε)
    (hs : e/l - price*(v/l^2) ≤ ε/(2*l)) : e < ε := by
  have left_id : (e/l - price*(v/l^2)) * (2*l^2) = 2*l*e - 2*price*v := by
    field_simp [hl.ne'] <;> ring
  have right_id : (ε/(2*l)) * (2*l^2) = l*ε := by
    field_simp [hl.ne'] <;> ring
  have scaled := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*l^2 by positivity)
  rw [left_id, right_id] at scaled
  have cost : price*v ≤ price := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hp
  have product : l*e < l*ε := by linarith only [scaled, cost, hprice]
  exact lt_of_mul_lt_mul_left product hl.le

/-- Odd dilations send any proposed density counterexample into the fixed
degree band, with its edge excess decreasing more slowly than its vacancy. -/
theorem root_of_bandCap (η price : ℝ) (hη : 0 < η) (hp : 0 ≤ price)
    (hcap : BandCap η price) : type_of% @Erdos86.erdos_86 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1/η) (2*price/ε))
  let l : ℕ := 2*k+1
  have hlNat : 0 < l := by dsimp [l]; omega
  have hl : 0 < (l : ℝ) := by exact_mod_cast hlNat
  have hkl : (k : ℝ) ≤ l := by
    exact_mod_cast (show k ≤ l by dsimp [l]; omega)
  have hbig := hk.trans_le hkl
  have hband : 1/(l : ℝ) ≤ η := by
    apply (div_le_iff₀ hl).mpr
    have h := (div_lt_iff₀ hη).mp ((le_max_left (1/η) (2*price/ε)).trans_lt hbig)
    linarith only [h]
  have hprice : 2*price < (l : ℝ)*ε :=
    (div_lt_iff₀ hε).mp ((le_max_right (1/η) (2*price/ε)).trans_lt hbig)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcap (ε/(2*(l : ℝ))) (by positivity))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  intro H hH hedge
  by_contra hf
  have hnNat : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hnl : n ≤ l*n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ l from hlNat)
  have hlarge : N ≤ l*n := ((le_max_left N 1).trans hn).trans hnl
  obtain ⟨M, hM, hmfree, hmBand, hmEdge, hmVac⟩ := dilate hnNat H hH hf k
  have hfixed : Band η M := by
    intro v
    exact (hmBand v).trans (mul_le_mul_of_nonneg_right hband (by positivity))
  have hscore := hN (l*n) hlarge M hM hmfree hfixed
  rw [hmEdge, hmVac] at hscore
  have hsmall := recover_excess hl hp (vacancy_le_one hnNat H) hprice hscore
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hden : 0 < (n : ℝ)*2^(n-1 : ℕ) := by positivity
  have hedge' : 1/2 + ε ≤ (H.edgeSet.ncard : ℝ)/((n : ℝ)*2^(n-1 : ℕ)) := by
    apply (le_div_iff₀ hden).mpr
    linarith only [hedge]
  unfold excess at hsmall
  linarith only [hsmall, hedge']

theorem root_iff_bandCap (η price : ℝ) (hη : 0 < η) (hp : 0 ≤ price) :
    (type_of% @Erdos86.erdos_86) ↔ BandCap η price := by
  constructor
  · intro root b hb
    filter_upwards [cap_of_root price hp root b hb] with n hc
    exact fun G hG hf _ => hc G hG hf
  · exact root_of_bandCap η price hη hp

end MathFleet.W58.DegreeBandCriterion

#print axioms MathFleet.W58.DegreeBandCriterion.root_iff_bandCap
