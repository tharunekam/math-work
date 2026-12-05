import BoundedTraceEquiv
import HookContentForwardInverse
import FixedShapeFromHookContent

/-- The fixed-shape correspondence of Panova and Śniady. The two modified
jeu-de-taquin scans give inverse signed hook–content maps. Their separated
integer labels give the ordinary hook bijection. Matching equal hook
lengths, cutting the labeling and cancelling the common finite tag yield
the bijection on the registered tableau and subset types. -/
theorem OMA.solution : type_of% @OMA.S_mo_270482.main :=
  TableauFleet.fixedShape_of_bounded_traces
    (fun shape k _ => ⟨TableauFleet.hcTrace_from_left shape k (TableauFleet.hcBackward_forward shape)⟩)
