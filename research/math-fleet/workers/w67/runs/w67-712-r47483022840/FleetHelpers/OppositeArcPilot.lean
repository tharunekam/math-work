import FleetHelpers.OppositeArcCertificate

namespace FleetHelpers.OppositeArcPilot

open OppositeArcCertificate

/-- First lexicographic-bit row of the immutable 13,577-member 173-edge roster. -/
def ordinaryWord : String := "0000000111100000011110100011110011111100011111111111111111110000001000001111111100000001111110001011111111111111111100010010001111001111110001111111111111111111000000100111111100000011111111111111100010011111111110100000000001010111111111111111110001000000000001110100000111010111011101"

def linkMasks : Array (Array Nat) := #[
  #[0, 7680, 7680, 7712, 8064, 7688, 8064, 8016, 7888, 510, 510, 510, 510],
  #[7680, 0, 7688, 244, 8072, 6664, 8072, 8024, 7888, 1525, 5077, 501, 1525],
  #[7680, 7688, 0, 7714, 8064, 7688, 8064, 8016, 7888, 507, 507, 507, 507],
  #[7712, 244, 7714, 0, 7970, 215, 7970, 7970, 7888, 1493, 5077, 469, 1493],
  #[8064, 8072, 8064, 7970, 0, 8072, 6016, 103, 111, 2159, 2159, 5679, 2159],
  #[7688, 6664, 7688, 215, 8072, 0, 8072, 8024, 7888, 1495, 5077, 471, 1495],
  #[8064, 8072, 8064, 7970, 6016, 8072, 0, 55, 63, 6207, 2111, 5679, 2623],
  #[8016, 8024, 8016, 7970, 103, 8024, 55, 0, 47, 6191, 2095, 5679, 2607],
  #[7888, 7888, 7888, 7888, 111, 7888, 63, 47, 0, 6191, 2095, 5679, 2607],
  #[510, 1525, 507, 1493, 2159, 1495, 6207, 6191, 6191, 0, 6186, 1488, 1472],
  #[510, 5077, 507, 5077, 2159, 5077, 2111, 2095, 2095, 6186, 0, 5072, 2602],
  #[510, 501, 507, 469, 5679, 471, 5679, 5679, 5679, 1488, 5072, 0, 1488],
  #[510, 1525, 507, 1493, 2159, 1495, 2623, 2607, 2607, 1472, 2602, 1488, 0]]

def conflict (i j k : Nat) : Bool :=
  (((linkMasks[i]?).getD #[])[j]?).getD 0 |>.testBit k

def tape : List Nat := [20, 72, 0, 0, 16, 0, 0]

def encoded : List Bool :=
  (List.range 13).flatMap fun i =>
    (List.range 13).flatMap fun j =>
      ((List.range 13).filter fun k => decide (i < j ∧ j < k)).map (conflict i j)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem encoded_source : encoded = ordinaryWord.toList.map (· == '1') := by decide +kernel

theorem ordinary_edges : (encoded.filter id).length = 173 := by decide +kernel

theorem audited : verify 13 59 conflict tape = true := by decide +kernel

theorem fewer_than_fifty_nine (choose : Rows) (loopFree : ∀ i, choose i i = false)
    (hi : LocallyIndependent conflict choose) (ho : OppositeFree choose) :
    arcCount 13 choose < 59 :=
  verify_sound 13 59 conflict tape audited choose loopFree hi ho

end FleetHelpers.OppositeArcPilot
