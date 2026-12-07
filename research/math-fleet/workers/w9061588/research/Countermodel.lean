import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2
import Gauge
import Poincare
import ZeroModel

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open YangMillsCountermodel

/-- A zero spectral hierarchy obeys all raw constructor fields required by H2. -/
theorem OMA.disproof : ¬ (OMA.R_wpc_yang_mills_existence_and_mass_gap_R2.H2) := by
  intro h
  obtain ⟨T, hT⟩ := noGapModel trivialWilson (trivialPoincare zeroH zeroLabels)
  apply hT
  apply h trivialGauge trivialWilson T
  exact ⟨1, 100, 1, by norm_num, by norm_num, by norm_num, by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)
    linarith⟩
