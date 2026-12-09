import GhostBoardFubini
import GhostColumnAssembly

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace WastlundGhostStageCoefficients
open WastlundGhostBoardFubini WastlundGhostBoardMatchingLimit WastlundGhostSwitch
open WastlundGhostPhysicalTriangle WastlundGhostColumnAssembly WastlundGhostRecurrenceLimit

abbrev fullRate (m c i d : ℕ) (z : ℂ) : ℝ → ℂ :=
  columnExpectation (recordedData (family (R:=Fin m) i (univ : Set (Fin c))) z d)

abbrev mixedRate (m c j d : ℕ) (z : ℂ) : ℝ → ℂ :=
  columnExpectation (mixedData (small (R:=Fin m) j univ (⟨0,Nat.zero_lt_succ c⟩ : Fin (c+1)))
    (family (j+1) univ) z d)

/-- An identity about positive-rate expectations on a single actual board.
The finite-volume and integral limits are not assumptions here. -/
def atRate (m c j d : ℕ) (z : ℂ) : Prop :=
  let r := ((m-j+d : ℕ):ℝ)
  let s := ((m-j+d+1 : ℕ):ℝ)
  ∀ h : ℝ, 0 < h → fullRate m (c+1) (j+1) (d+1) z h =
    (h/(r+h)) • mixedRate m c j d z h + (s/(s+h)) • mixedRate m c j (d+1) z h

theorem toCoefficient {k m n j d : ℕ} (hi : j+1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) (hphys : atRate m (n-k+j) j d z) :
    ((m-(j+1)+(d+1):ℕ):ℂ)*F k m n z (j+1) (d+1) =
      A k m n z (j+1) d + ((m-(j+1)+(d+1):ℕ):ℂ)*A k m n z (j+1) (d+1) := by
  let r : ℝ := ((m-j+d:ℕ):ℝ)
  let s : ℝ := ((m-j+d+1:ℕ):ℝ)
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast (show 0 < m-j+d by omega)
  have hs : 0 < s := by dsimp only [s]; exact_mod_cast (show 0 < m-j+d+1 by omega)
  let b : Fin (n-k+j+1) := ⟨0,Nat.zero_lt_succ _⟩
  have hfull : Tendsto (scaled (d+1) (fullRate m (n-k+j+1) (j+1) (d+1) z))
      (𝓝[>] (0:ℝ)) (𝓝 (F k m n z (j+1) (d+1))) :=
    stageRecordedColumns hi hm hn univ z (d+1) hz
  have hmix (t : ℕ) : Tendsto (scaled t (mixedRate m (n-k+j) j t z))
      (𝓝[>] (0:ℝ)) (𝓝 (A k m n z (j+1) t)) :=
    stageMixedColumns hi hm hn univ univ b z t hz
  have hboth := succLimit d (fullRate m (n-k+j+1) (j+1) (d+1) z)
    (mixedRate m (n-k+j) j d z) (mixedRate m (n-k+j) j (d+1) z)
    hr hs (A k m n z (j+1) d) (A k m n z (j+1) (d+1)) hphys (hmix d) (hmix (d+1))
  have e := raceCleared hr (tendsto_nhds_unique hfull hboth)
  have hr' : (r:ℂ) = ((m-j+d:ℕ):ℂ) := by dsimp only [r]; norm_cast
  rw [hr'] at e
  have ix : m-(j+1)+(d+1)=m-j+d := by omega
  simpa only [ix] using e

end WastlundGhostStageCoefficients
