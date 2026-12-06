import RoundInitial
import RoundFinal
import Backward
import RecoveryAssembly
import OMAReductions.R_mo_515627_R1

namespace OMA.TspRecovery
open OMA.S_mo_515627

theorem all_finished (tour : Bool) (hp : endpointStep) (cycle : tour=true → cycleFromPath) :
    AllFinished tour := by
  intro o valid n hn w
  let limit := (n+1)^7
  obtain ⟨j,price,s,a,b,setup,initial⟩ := initialize_round tour n hn w o limit
  have cap : n≤limit := W254.size_le_cap n
  have size : 2≤(firstActive tour n).length := by
    cases tour <;> simp [firstActive] <;> omega
  have nodup : (firstActive tour n).Nodup := List.nodup_range
  have step : RoundStep (AtRound tour n w) (program tour) (inputWeight n w)
      (logicalWeight tour n w) o limit n := round_step tour n w o valid hp limit cap
  have finish : RoundFinish (AtRound tour n w) (program tour) (inputWeight n w) o limit n :=
    round_final tour n w o limit
  obtain ⟨k,t,tail,run,budget,halt,output,opt⟩ := first_rounds step finish size nodup initial
  refine ⟨j+k,t,setup.trans run,?_,halt,?_⟩
  · have m : (firstActive tour n).length-1≤n := by simp [firstActive]; omega
    have mul := Nat.mul_le_mul_right (W254.roundCost n) m
    unfold W254.programBound
    omega
  · unfold outputOrder
    rw [output]
    cases tour with
    | false =>
      change admissiblePath n (effectiveWeight n w) tail
      simpa [firstActive,logicalWeight,admissiblePath,PathOptimal] using opt
    | true =>
      change admissibleTour n (effectiveWeight n w) ((n-1)::tail)
      exact cycle_of_optimal_shift (cycle rfl) n hn (effectiveWeight n w) (effectiveWeight_symm n w)
        tail opt.1 opt.2

end OMA.TspRecovery

/-- Polynomial endpoint and tour recovery in the specified real register machine.
The endpoint-pinning algorithm and path-to-tour shift are due to @RGerhardt-Pressmind. -/
theorem OMA.solution : OMA.R_mo_515627_R1.H3 :=
  OMA.TspRecovery.recovery_from_traces
    (fun hp => OMA.TspRecovery.all_finished false hp (by intro h; cases h))
    (fun hp hc => OMA.TspRecovery.all_finished true hp (fun _ => hc))

#print axioms OMA.solution
