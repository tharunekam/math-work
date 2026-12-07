import TerminalFixedPoints
import W854AcceptedEarly

/-! The second import is the original accepted file under the local module name
used by this independent check. Its source bytes and official receipt are bound
in physical-replay.json and the publication archive. -/

theorem W854.ExactTerminal.unconditional16 :
    (W854.Forward.step 16)^[850] 1 = 1868322 :=
  W854.ExactTerminal.exact16 W854.SmallRanks.rank16_183 W854.SmallTrajectories.slope16

#print axioms W854.ExactTerminal.unconditional16

theorem W854.ExactTerminal.unconditional17 :
    (W854.Forward.step 17)^[850] 1 = 5439831 :=
  W854.ExactTerminal.exact17 W854.SmallRanks.rank17_169 W854.SmallTrajectories.slope17

#print axioms W854.ExactTerminal.unconditional17
