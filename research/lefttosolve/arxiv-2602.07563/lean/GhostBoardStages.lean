import GhostBoardMatchingLimit
import GhostCompetitor

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardStages

open WastlundGhostBoardSections WastlundExponentialBoard WastlundGhostBoardMoments
open WastlundGhostBoardLimit WastlundGhostBoardMatchingLimit WastlundGhostCompetitor
open WastlundGhostDeletion WastlundGhostSwitch

def ratio (k m n : ℕ) : ℝ := (k : ℝ) / ((m:ℝ)*n)

theorem ratio_nonnegative (k m n : ℕ) : 0 ≤ ratio k m n := by
  unfold ratio
  positivity

theorem ratio_le_one {k m n : ℕ} (hkm : k ≤ m) : ratio k m n ≤ 1 := by
  by_cases hm : m=0
  · simp [ratio,hm]
  by_cases hn : n=0
  · simp [ratio,hn]
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk' : (k:ℝ) ≤ m := by exact_mod_cast hkm
  apply (div_le_one (mul_pos hm' (lt_of_lt_of_le zero_lt_one hn'))).mpr
  exact hk'.trans (by nlinarith only [mul_nonneg hm'.le (sub_nonneg.mpr hn')])

theorem stageRatio {i k m n : ℕ} (hik : i ≤ k) (hkn : k ≤ n) :
    ratio i m (n-k+i) ≤ ratio k m n := by
  by_cases hm : m=0
  · simp [ratio,hm]
  by_cases hi : i=0
  · simpa [hi,ratio] using ratio_nonnegative k m n
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < ((n-k+i : ℕ):ℝ) := by exact_mod_cast (show 0 < n-k+i by omega)
  have hik' : (i:ℝ) ≤ k := by exact_mod_cast hik
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  unfold ratio
  rw [div_le_div_iff₀ (mul_pos hm' ha) (mul_pos hm' hn'),Nat.cast_add,Nat.cast_sub hkn]
  nlinarith only [mul_nonneg (mul_nonneg hm'.le (sub_nonneg.mpr hik')) (sub_nonneg.mpr hkn')]

theorem diskTilt {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (z : ℂ)
    (hz : ‖z‖ < (m:ℝ)*n/k) : max z.re 0 * ratio k m n < 1 := by
  by_cases hk : k=0
  · simp [hk,ratio]
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmz : max z.re 0 ≤ ‖z‖ := max_le (Complex.re_le_norm z) (norm_nonneg _)
  unfold ratio
  rw [← mul_div_assoc,div_lt_one (mul_pos hm' hn')]
  exact (mul_le_mul_of_nonneg_right hmz hk'.le).trans_lt ((lt_div_iff₀ hk').mp hz)

theorem stageTilt {i k m n : ℕ} (hik : i ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (z : ℂ)
    (hz : ‖z‖ < (m:ℝ)*n/k) : max z.re 0 * ratio i m (n-k+i) < 1 :=
  (mul_le_mul_of_nonneg_left (stageRatio hik hkn) (le_max_right _ _)).trans_lt
    (diskTilt hkm hkn z hz)

theorem fullCompetitor {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (S : Set (Fin n)) :
    ordinaryCompetitor (family (R:=Fin m) k S) (ratio k m n) := by
  apply Filter.Eventually.of_forall
  intro a
  obtain ⟨s,hs,hp⟩ := fullBase hkm hkn a
  refine ⟨s,⟨hs.1,hs.2.1,fun c hc => False.elim (hs.2.2 c hc)⟩, hs.2.2, ?_⟩
  exact hp (fun _ => 0)

theorem deletedCompetitor {k m n : ℕ} (hkm : k+1 ≤ m) (hkn : k ≤ n)
    (S : Set (Fin (n+1))) (b : Fin (n+1)) :
    ordinaryCompetitor (small (R:=Fin m) k S b) (ratio (k+1) m (n+1)) := by
  filter_upwards [ae_nonnegative m (n+1)] with a ha
  obtain ⟨s,hs,hp⟩ := deletedBase hkm hkn b a ha
  refine ⟨s,⟨⟨hs.1.1,hs.1.2.1,fun c hc => False.elim (hs.1.2.2 c hc)⟩,hs.2⟩,
    hs.1.2.2,?_⟩
  simpa only [ratio,boardTotal,Nat.cast_add,Nat.cast_one] using hp (fun _ => 0)

theorem physicalRecorded {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (S : Set (Fin n)) (z : ℂ) (d : ℕ) (ht : max z.re 0 * ratio k m n < 1) :
    let F := family (R:=Fin m) k S
    Tendsto (fun h => ∫ a, current d (recordedData F z d) h a ∂boardLaw m n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m n)) :=
  recordedBoardLimit _ z d (ratio_nonnegative _ _ _) (ratio_le_one hkm) ht
    (fullCompetitor hkm hkn S)

theorem physicalMixed {k m n : ℕ} (hkm : k+1 ≤ m) (hkn : k ≤ n)
    (S T : Set (Fin (n+1))) (b : Fin (n+1)) (z : ℂ) (d : ℕ)
    (ht : max z.re 0 * ratio (k+1) m (n+1) < 1) :
    let F := small (R:=Fin m) k S b
    let G := family (R:=Fin m) (k+1) T
    Tendsto (fun h => ∫ a, current d (mixedData F G z d) h a ∂boardLaw m (n+1)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m (n+1))) :=
  mixedBoardLimit _ _ z d (ratio_nonnegative _ _ _) (ratio_le_one hkm) ht
    (deletedCompetitor hkm hkn S b) (fullCompetitor hkm (Nat.succ_le_succ hkn) T)

theorem stageRecorded {i k m n : ℕ} (hik : i ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (S : Set (Fin (n-k+i))) (z : ℂ) (d : ℕ) (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := family (R:=Fin m) i S
    Tendsto (fun h => ∫ a, current d (recordedData F z d) h a ∂boardLaw m (n-k+i)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m (n-k+i))) :=
  physicalRecorded (hik.trans hkm) (by omega) S z d (stageTilt hik hkm hkn z hz)

theorem stageMixed {i k m n : ℕ} (hik : i+1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (S T : Set (Fin (n-k+i+1))) (b : Fin (n-k+i+1)) (z : ℂ) (d : ℕ)
    (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := small (R:=Fin m) i S b
    let G := family (R:=Fin m) (i+1) T
    Tendsto (fun h => ∫ a, current d (mixedData F G z d) h a ∂boardLaw m (n-k+i+1)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m (n-k+i+1))) :=
  physicalMixed (hik.trans hkm) (by omega) S T b z d (stageTilt hik hkm hkn z hz)

end WastlundGhostBoardStages
