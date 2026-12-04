import GhostZeroEndpoint
import GhostBoardMatchingLimit
import GhostCompetitor

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace WastlundGhostRegisteredLimit

open WastlundExponentialBoard WastlundGhostZeroEndpoint WastlundGhostOrdinaryDistinct
open WastlundGhostBoardMoments WastlundGhostBoardLimit WastlundGhostBoardMatchingLimit
open WastlundGhostSwitch

theorem coefficient_eq {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) :
    (∫ a, cubeSum 0 (recordedCubes (family k (univ : Set (Fin n))) z 0) a ∂boardLaw m n) =
    ∫ a : WastlundGhostOrdinaryDistinct.Board m n in {a | ∀ i j, 0 ≤ a i j},
      Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j : ℝ):ℂ)) :=
  registeredRaw hm hn z boardTotal

/-- For all parameters of the registered conjecture, letting the independent
ghost clock rate tend to zero recovers the literal quadrant integral. The
physical degree-zero limit has no assumed competitor or integrability input. -/
theorem registeredLimit {k m n : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    Tendsto (fun h => ∫ a, current 0 (recordedData (family k (univ : Set (Fin n))) z 0) h a
      ∂boardLaw m n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a : WastlundGhostOrdinaryDistinct.Board m n in {a | ∀ i j, 0 ≤ a i j},
        Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j : ℝ):ℂ)))) := by
  let q : ℝ := (k:ℝ)/((m:ℝ)*n)
  have hkr : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hmr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hmn : 0 < (m:ℝ)*n := mul_pos hmr (by linarith)
  have hq : 0 ≤ q := div_nonneg hkr.le hmn.le
  have hq₁ : q ≤ 1 := by
    apply (div_le_one hmn).mpr
    have h : (k:ℝ) ≤ m := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_left hnr hmr.le]
  have ht : max z.re 0*q < 1 := by
    have hr : max z.re 0 < ((m:ℝ)*n)/k :=
      max_lt (Complex.re_le_norm z |>.trans_lt hz) (div_pos hmn hkr)
    change max z.re 0*((k:ℝ)/((m:ℝ)*n)) < 1
    rw [← mul_div_assoc, div_lt_one hmn]
    exact (lt_div_iff₀ hkr).mp hr
  have hc : ordinaryCompetitor (family (R:=Fin m) k (univ : Set (Fin n))) q := by
    apply Filter.Eventually.of_forall
    intro a
    obtain ⟨s,hs,hp⟩ := WastlundGhostCompetitor.fullBase hm hn a
    exact ⟨s,⟨hs.1,hs.2.1, fun _ _ => trivial⟩,hs.2.2,hp (fun _ => 0)⟩
  have hfin := recordedBoardLimit (family (R:=Fin m) k (univ : Set (Fin n))) z 0 hq hq₁ ht hc
  rwa [coefficient_eq hm hn z] at hfin

end WastlundGhostRegisteredLimit
