import FleetHelpers.ElevenTerminalCase0
import FleetHelpers.ElevenTerminalCase1
import FleetHelpers.ElevenTerminalCase2
import FleetHelpers.ElevenTerminalCase3
import FleetHelpers.ElevenTerminalCase4
import FleetHelpers.ElevenTerminalCase5
import FleetHelpers.ElevenTerminalCase6
import FleetHelpers.ElevenTerminalCase7
import FleetHelpers.ElevenTerminalCase8
import FleetHelpers.ElevenTerminalCase9
import FleetHelpers.ElevenTerminalCase10
import FleetHelpers.ElevenTerminalCase11
import FleetHelpers.ElevenTerminalCase12
import FleetHelpers.ElevenTerminalCase13
import FleetHelpers.ElevenTerminalCase14
import FleetHelpers.ElevenTerminalCase15
import FleetHelpers.ElevenTerminalCase16
import FleetHelpers.ElevenTerminalCase17
import FleetHelpers.ElevenTerminalCase18
import FleetHelpers.ElevenTerminalCase19

namespace FleetHelpers.ElevenTerminal
open FleetHelpers.DualCertificate

theorem reject (id : CaseID) (x : List Int) : Holds (stage id).model.input x → False := by
  cases id with
  | c0 => exact Case0.reject x
  | c1 => exact Case1.reject x
  | c2 => exact Case2.reject x
  | c3 => exact Case3.reject x
  | c4 => exact Case4.reject x
  | c5 => exact Case5.reject x
  | c6 => exact Case6.reject x
  | c7 => exact Case7.reject x
  | c8 => exact Case8.reject x
  | c9 => exact Case9.reject x
  | c10 => exact Case10.reject x
  | c11 => exact Case11.reject x
  | c12 => exact Case12.reject x
  | c13 => exact Case13.reject x
  | c14 => exact Case14.reject x
  | c15 => exact Case15.reject x
  | c16 => exact Case16.reject x
  | c17 => exact Case17.reject x
  | c18 => exact Case18.reject x
  | c19 => exact Case19.reject x

#print axioms reject
end FleetHelpers.ElevenTerminal
