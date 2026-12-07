import Good
import Iteration
import Trimming
import TowerBudget

namespace E138Regularity

open OMA.E138Regularity Finset

/-- The ordinary interval inverse statement in degree d. A progression may
begin below its common difference, so its first term has index zero. -/
def IntervalInverseAt (k d : ℕ) : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ χ : ℕ → Fin 2,
    (M:ℝ)^(d+2) * tolerance k^(2^(d+1)) ≤ integerCubeMass (d+1) M (balanced χ M) →
    ∃ b q m : ℕ, 0 < q ∧ (∀ j < m, 1 ≤ b+j*q ∧ b+j*q ≤ M) ∧
      chapmanGain k d * (M:ℝ)^chapmanGain k d ≤ (m:ℝ) ∧
      (density χ M + chapmanGain k d) * (m:ℝ) ≤
        (((range m).filter fun j => χ (b+j*q) = 0).card : ℝ)

/-- Above the order-two case the interval inverse theorem is the analytic input.
All prime embeddings, endpoint losses, density iteration, and tower bounds are
handled here. -/
theorem uniform_of_interval_inverse {k d : ℕ} (hk : 3 ≤ k) (hs : order k = d+1)
    (hd : d+2 ≤ k) (inverse : IntervalInverseAt k d) (χ : ℕ → Fin 2) :
    ∃ W : Window (2^(2^(2^(2^(2^(k+9)))))), Good k (W.colour χ) W.len := by
  apply uniform_window_of_steps (T := lastStage k) (θ := stepGain k)
    (lengths := fun i => lengthAt (stageLevel k i)) χ
    (le_trans (by omega : lengthAt (stageLevel k 0) ≤ 2*lengthAt (stageLevel k 0))
      stage_zero_twice_le_host) (lastStage_gain k)
  intro i hi M hM ψ
  have hbig := (le_max_right (2^500) (1024*k*2^k)).trans ((stage_large_floor hk hi.le).trans hM)
  have hpos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 1024*k*2^k) hbig
  obtain ⟨p,hp,lo,hi4⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M) (by omega)
  obtain ⟨P,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  by_cases h : cyclicMass (order k) P M ψ <
      ((P+1:ℕ):ℝ)^(order k+1) * tolerance k^(2^order k)
  · exact Or.inl ⟨P,hp,lo,by omega,by omega,h⟩
  right
  have hlarge := le_of_not_gt h
  rw [mass_eq _ _ _ _ lo, hs] at hlarge
  have base : (M:ℝ) ≤ ((P+1:ℕ):ℝ) := by exact_mod_cast (show M ≤ P+1 by omega)
  have tol : 0 ≤ tolerance k := by unfold tolerance; positivity
  have hcube : (M:ℝ)^(d+2)*tolerance k^(2^(d+1)) ≤ integerCubeMass (d+1) M (balanced ψ M) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) base (d+2)) (pow_nonneg tol _)).trans hlarge
  obtain ⟨b,q,m,hq,fit,hlen,hδ⟩ := inverse M hpos ψ hcube
  obtain ⟨hm,mlen,reserve⟩ := chapman_step_trimmed hk hd hi hM hlen
  have hθ : 0 ≤ stepGain k := by unfold stepGain; positivity
  have margin : 2*stepGain k ≤ chapmanGain k d := by
    have := four_stepGain_le_chapmanGain hk hd
    linarith
  obtain ⟨V,hv,hgain⟩ := trim_first ψ hm hq fit hθ margin reserve hδ
  refine ⟨V,?_,hgain⟩
  rw [hv]
  exact stage_step hk hi hM mlen

end E138Regularity
