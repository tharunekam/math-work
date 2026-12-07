prelude
import FirstRed64Seed
import FirstRed68Seed
import FirstRed74Seed
import FirstRed78Seed
import GreenTerminalIsolated

namespace OMA.GreenP110Replay

/-- The first four seed witnesses and the three terminal witnesses exhaust the
registered H3 color cases. The terminal proof uses its own namespace so both
independently checked implementations can share a Lean environment. -/
theorem H3_from_terminal_profiles :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 :=
  OMA.W315FirstRed.SourceH3.from_closed
    FirstRed64_seed FirstRed68_seed FirstRed74_seed FirstRed78_seed
    OMT.W315FirstRed.Window.Fast.HuffmanProfile12.closed
    OMT.W315FirstRed.Window.Fast.HuffmanProfile13.closed
    OMT.W315FirstRed.Window.Fast.HuffmanProfile14.closed

#print axioms OMA.GreenP110Replay.H3_from_terminal_profiles
end OMA.GreenP110Replay
