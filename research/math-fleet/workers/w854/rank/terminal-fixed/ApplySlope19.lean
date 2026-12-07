import TerminalFixedPoints
import W854AcceptedSlope19

/-! The second import is the original accepted file under the local module name
used by this independent check. Its source bytes and official receipt are bound
in physical-replay.json and the publication archive. -/

theorem W854.ExactTerminal.unconditional19 :
    (W854.Forward.step 19)^[850] 1 = 30841311 :=
  W854.ExactTerminal.exact19 W854.LastRank19.rank231 W854.LastRank19.slope19

#print axioms W854.ExactTerminal.unconditional19
