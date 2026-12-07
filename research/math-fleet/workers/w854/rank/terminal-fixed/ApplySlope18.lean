import TerminalFixedPoints
import W854AcceptedSlope18

/-! The second import is the original accepted file under the local module name
used by this independent check. Its source bytes and official receipt are bound
in physical-replay.json and the publication archive. -/

theorem W854.ExactTerminal.unconditional18 :
    (W854.Forward.step 18)^[850] 1 = 13035617 :=
  W854.ExactTerminal.exact18 W854.SingleRank18.rank234 W854.SingleRank18.slope18

#print axioms W854.ExactTerminal.unconditional18
