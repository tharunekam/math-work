module
prelude
public import FinalForest
@[expose] public section

@[export witeg_row]
def nativeRow (w zExp modeId : Nat) : WitegForest.Count :=
  let mode : WitegForest.Mode := if modeId == 0 then .ordinary else if modeId == 1 then .parity else .sixHoles
  WitegForest.searchMode w zExp mode
