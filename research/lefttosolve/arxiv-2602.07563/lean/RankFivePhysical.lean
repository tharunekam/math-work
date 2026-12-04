import GhostHOneStepCandidate
import RankFiveR1Disk

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace WastlundRankFivePhysical

open WastlundGhostPhysicalTriangle WastlundRankFiveBoxRecurrence

/-- The original random-assignment integral has the cleared twenty-equation
numerator throughout its proposed open disk. -/
theorem numerator {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) (z : ℂ)
    (hz : ‖z‖ < ((m : ℝ)*n)/5) :
    (horizon n * denominator m n z) * registeredIntegralValue 5 m n z =
      forwardNumerator m n z := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result 5 m n (by decide) hm hn z hz
  have h := forwardNumerator_eq m n hm hn z L h0 ho hd
  rw [hv] at h
  exact h

/-- Conjecture 11 for matching size five and every feasible rectangular board. -/
theorem nonzero {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) (z : ℂ)
    (hz : ‖z‖ < ((m : ℝ)*n)/5) : registeredIntegralValue 5 m n z ≠ 0 := by
  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result 5 m n (by decide) hm hn z hz
  change WastlundGhostH1Assembly.momentGF 5 m n z ≠ 0
  rw [← hv]
  exact WastlundRankFiveR1.r1_H2 m n hm hn z hz L h0 ho hd

/-- The conclusion with the finite matching minimum and the exponential
integral written out explicitly. -/
theorem literal_integral {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) (z : ℂ)
    (hz : ‖z‖ < ((m : ℝ)*n)/5) :
    (∫ a : Fin m → Fin n → ℝ in {a | ∀ i j, 0 ≤ a i j},
      Complex.exp (z * Complex.ofReal (sInf {v : ℝ | ∃ (row : Fin 5 ↪ Fin m) (col : Fin 5 ↪ Fin n),
        v = ∑ i, a (row i) (col i)}) - ((∑ i, ∑ j, a i j : ℝ) : ℂ))) ≠ 0 :=
  nonzero hm hn z hz

end WastlundRankFivePhysical
