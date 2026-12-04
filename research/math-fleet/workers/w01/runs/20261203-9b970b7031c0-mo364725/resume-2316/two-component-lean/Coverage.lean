import Cover0
import Cover1
import Cover2
import Cover3
import Cover4
namespace W01MO364725.TwoComponent
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem actual_lookup (a b c d e f : Fin 5) : hit a b c d e f = true := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact cov000 d e f
  · exact cov001 d e f
  · exact cov002 d e f
  · exact cov003 d e f
  · exact cov004 d e f
  · exact cov010 d e f
  · exact cov011 d e f
  · exact cov012 d e f
  · exact cov013 d e f
  · exact cov014 d e f
  · exact cov020 d e f
  · exact cov021 d e f
  · exact cov022 d e f
  · exact cov023 d e f
  · exact cov024 d e f
  · exact cov030 d e f
  · exact cov031 d e f
  · exact cov032 d e f
  · exact cov033 d e f
  · exact cov034 d e f
  · exact cov040 d e f
  · exact cov041 d e f
  · exact cov042 d e f
  · exact cov043 d e f
  · exact cov044 d e f
  · exact cov100 d e f
  · exact cov101 d e f
  · exact cov102 d e f
  · exact cov103 d e f
  · exact cov104 d e f
  · exact cov110 d e f
  · exact cov111 d e f
  · exact cov112 d e f
  · exact cov113 d e f
  · exact cov114 d e f
  · exact cov120 d e f
  · exact cov121 d e f
  · exact cov122 d e f
  · exact cov123 d e f
  · exact cov124 d e f
  · exact cov130 d e f
  · exact cov131 d e f
  · exact cov132 d e f
  · exact cov133 d e f
  · exact cov134 d e f
  · exact cov140 d e f
  · exact cov141 d e f
  · exact cov142 d e f
  · exact cov143 d e f
  · exact cov144 d e f
  · exact cov200 d e f
  · exact cov201 d e f
  · exact cov202 d e f
  · exact cov203 d e f
  · exact cov204 d e f
  · exact cov210 d e f
  · exact cov211 d e f
  · exact cov212 d e f
  · exact cov213 d e f
  · exact cov214 d e f
  · exact cov220 d e f
  · exact cov221 d e f
  · exact cov222 d e f
  · exact cov223 d e f
  · exact cov224 d e f
  · exact cov230 d e f
  · exact cov231 d e f
  · exact cov232 d e f
  · exact cov233 d e f
  · exact cov234 d e f
  · exact cov240 d e f
  · exact cov241 d e f
  · exact cov242 d e f
  · exact cov243 d e f
  · exact cov244 d e f
  · exact cov300 d e f
  · exact cov301 d e f
  · exact cov302 d e f
  · exact cov303 d e f
  · exact cov304 d e f
  · exact cov310 d e f
  · exact cov311 d e f
  · exact cov312 d e f
  · exact cov313 d e f
  · exact cov314 d e f
  · exact cov320 d e f
  · exact cov321 d e f
  · exact cov322 d e f
  · exact cov323 d e f
  · exact cov324 d e f
  · exact cov330 d e f
  · exact cov331 d e f
  · exact cov332 d e f
  · exact cov333 d e f
  · exact cov334 d e f
  · exact cov340 d e f
  · exact cov341 d e f
  · exact cov342 d e f
  · exact cov343 d e f
  · exact cov344 d e f
  · exact cov400 d e f
  · exact cov401 d e f
  · exact cov402 d e f
  · exact cov403 d e f
  · exact cov404 d e f
  · exact cov410 d e f
  · exact cov411 d e f
  · exact cov412 d e f
  · exact cov413 d e f
  · exact cov414 d e f
  · exact cov420 d e f
  · exact cov421 d e f
  · exact cov422 d e f
  · exact cov423 d e f
  · exact cov424 d e f
  · exact cov430 d e f
  · exact cov431 d e f
  · exact cov432 d e f
  · exact cov433 d e f
  · exact cov434 d e f
  · exact cov440 d e f
  · exact cov441 d e f
  · exact cov442 d e f
  · exact cov443 d e f
  · exact cov444 d e f

theorem actual_mem (a b c d e f : Fin 5) : ordered a b c d e f ∈ patterns.toList := by
  have h := actual_lookup a b c d e f
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fastOrder_correct] at h
  rw [← h.2, getElem!_pos patterns (hint a b c d e f) h.1]
  exact Array.getElem_mem_toList h.1

#print axioms actual_lookup
#print axioms actual_mem

end W01MO364725.TwoComponent
