import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R1
import Main
import AnalyticAudit
import PrimeWindows

/-! Compose Alpöge's RH theorem and Flamandzki's analytic proof at the exact OMA target. -/

namespace Fleet687.Provider

theorem gap_21_40 : OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R1.H1 :=
  Fleet687.PrimeWindows.natural_gap_of_epsilon (a := 21) (b := 40) (by decide) (by norm_num)
    fun ε hε => Filter.eventually_atTop.2 (analytic_window riemannHypothesis ε hε)

end Fleet687.Provider

#print axioms Fleet687.Provider.gap_21_40
