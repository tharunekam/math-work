import FleetHelpers.PredecessorRosters13
import FleetHelpers.RosterAlignment

namespace FleetHelpers.ThirteenRosterAlignment17
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

open FleetHelpers.RosterAlignment FleetHelpers.PredecessorRosters13

theorem r136 : Related 12 mixed 103892407511584380017320966915372392915563157971616665657499048857306671505439523798462 :=
  ⟨52,104638244338969493798779645921348022800316501691297455987896698473687876958470412882799,920298690538098,by decide +kernel,Or.inr (by decide +kernel)⟩

theorem r137 : Related 12 mixed 91758308075066275206472948161105480400430548856433694627644863569309824721001989471678 :=
  ⟨107,104638244338969493798779645921348022800316501691297455987896698549245740684384428022637,2721529856394258,by decide +kernel,Or.inr (by decide +kernel)⟩

theorem checked : Aligned 12 native17 mixed :=
  (RosterAlignment.cons r136 (RosterAlignment.cons r137 (RosterAlignment.nil 12 mixed)))

end FleetHelpers.ThirteenRosterAlignment17
