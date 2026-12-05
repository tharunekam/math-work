import FleetHelpers.OppositeArcCertificate

namespace FleetHelpers.UniformArcN12E134P00549
open FleetHelpers.OppositeArcCertificate

def ordinaryWord : String := "0111101101111001000101101110110111010010101111001110111110101101010110101011010101101110100101001101011101111110111001000101111001110111100100011011101000111011100011011101000111011100010111100111011111101110000011110110"
def linkMasks : Array (Array Nat) :=
  #[#[0,2936,312,3798,3790,1158,3738,2424,1670,3418,2936,1754],
   #[2936,0,2904,1445,1445,2905,1445,2648,2173,1189,2648,1445],
   #[312,2904,0,3811,3811,281,3738,2392,1699,3418,2904,1754],
   #[3798,1445,3811,0,289,3798,293,1831,3794,421,423,293],
   #[3790,1445,3811,289,0,3790,293,1831,3786,421,423,293],
   #[1158,2905,281,3798,3790,0,3738,2393,1670,3418,2905,1754],
   #[3738,1445,3738,293,293,3738,0,1831,3738,421,423,293],
   #[2424,2648,2392,1831,1831,2393,1831,0,2173,3162,2648,1831],
   #[1670,2173,1699,3794,3786,1670,3738,2173,0,2173,2173,1754],
   #[3418,1189,3418,421,421,3418,421,3162,2173,0,167,421],
   #[2936,2648,2904,423,423,2905,423,2648,2173,167,0,423],
   #[1754,1445,1754,293,293,1754,293,1831,1754,421,423,0]]
def conflict (i j k : Nat) : Bool :=
  (((linkMasks[i]?).getD #[])[j]?).getD 0 |>.testBit k
def tape : List Nat := [46,58,82,120,48,0,0,41,0,0,43,55,0,0,48,0,0,43,55,60,0,0,60,0,0,48,60,0,0,41,0,0,43,48,55,60,0,0,60,0,0,55,41,0,0,41,0,0,48,60,41,0,0,41,0,0,41,8,0,16,0,47,0,0,8,0,16,0,47,0,0]

def encoded : List Bool :=
  (List.range 12).flatMap fun i =>
    (List.range 12).flatMap fun j =>
      ((List.range 12).filter fun k => decide (i < j ∧ j < k)).map (conflict i j)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem encoded_source : encoded = ordinaryWord.toList.map (· == '1') := by decide +kernel
theorem ordinary_edges : (encoded.filter id).length = 134 := by decide +kernel
theorem audited : verify 12 51 conflict tape = true := by decide +kernel
theorem arc_bound (choose : Rows) (loopFree : ∀ i, choose i i = false)
    (hi : LocallyIndependent conflict choose) (ho : OppositeFree choose) :
    arcCount 12 choose < 51 :=
  verify_sound 12 51 conflict tape audited choose loopFree hi ho

end FleetHelpers.UniformArcN12E134P00549
