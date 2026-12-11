import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2

namespace E107ChildSmoke3823
open OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2

theorem empty_batch_preserves_start (i : Nat) (chunks : Nat → Nat × Nat) :
    trace_start i chunks =
      trace_extend i 9552 chunks [] (trace_start i chunks) (by rfl) := by
  rfl

/- The partially applied finalizer must also elaborate using only Nat data. -/
theorem child_interface (i : Nat) (chunks : Nat → Nat × Nat) : True := by
  have started := trace_start i chunks
  have extended := trace_extend i 9552 chunks [] started (by rfl)
  have finish := trace_finalize i 9551 chunks extended
  have same : finish = finish := rfl
  exact same.rec True.intro

#print axioms empty_batch_preserves_start
#print axioms child_interface
end E107ChildSmoke3823
