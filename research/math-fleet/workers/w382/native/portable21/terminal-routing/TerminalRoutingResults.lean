import TerminalRouting
import TerminalFarResults
import PhysicalRightRoute

namespace Erdos142Interval90.TerminalRouting
open FourTermInterval
open Erdos142Interval90.WholeRight (Safe)

def compactCheck := leftCheck MaskCapacity.Width23.cap (terminalLookup TerminalFar.terminalCases)

theorem compact_sound {left : Nat} (closed : compactCheck left = true) : Safe left :=
  left_sound MaskCapacity.Width23.upper
    (terminal_lookup_sound TerminalFar.all_terminal_cases) closed MixedFront.physical_right_coverage

#print axioms compact_sound
end Erdos142Interval90.TerminalRouting
