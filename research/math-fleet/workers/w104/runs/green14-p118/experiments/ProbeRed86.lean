import FailedLiterals
namespace Green14Packed.Sweep.Iteration.ProbeRed86
set_option maxHeartbeats 0
set_option maxRecDepth 30000
def base0 : List (Fin 218 × Bool) := [(86,true),(118,true),(217,true),(108,false),(109,false),(110,false),(111,false),(112,false),(113,false),(114,false),(115,false),(116,false),(117,false),(103,true),(90,false),(92,false),(94,false),(96,false),(98,false),(100,true),(84,false),(85,true),(72,false),(74,false),(76,true),(43,false),(61,true),(127,false),(142,false),(148,true)]
def forced0 : List (Fin 218 × Bool) := [(80,false),(83,false),(89,false),(95,false),(158,false)]
def base1 := forced0 ++ base0
def red0 : Nat := 0x3e0000000000000000000000000000000000000000000000000000000000000000000000004000000000001f0000000000000000000000000000000000007c00000000000000000f801f00000400000008007fe0100010001f000000000000000003e0000000000000000000000000000000000000000000000000000000000000000000000000000
def blue0 : Nat := 0x7c00000000000000000f800000000003ffffffffffff000000000007c1f07c1f07c000001f000000000007c1f00000000000000000000000000000000000f800000000000000000000000000000000000000000000000000000
def forced1 : List (Fin 218 × Bool) := [(146,false)]
def base2 := forced1 ++ base1
def red1 : Nat := 0x2000000000000000014000000400090006010002000000000000000
def blue1 : Nat := 0x40004000803ff005d61905000000080000000000
def forced2 : List (Fin 218 × Bool) := [(122,false)]
def base3 := forced2 ++ base2
def red2 : Nat := 0x2000000000000000010000004400090006010002000000000000000
def blue2 : Nat := 0x40044000803ff005d61905000000080000000000
def forced3 : List (Fin 218 × Bool) := [(59,false)]
def base4 := forced3 ++ base3
def red3 : Nat := 0x2000000000000000010000000400090006010002800000000000000
def blue3 : Nat := 0x40044000843ff005d61905000000080000000000
def forced4 : List (Fin 218 × Bool) := [(101,false),(107,false)]
def base5 := forced4 ++ base4
def red4 : Nat := 0xc00000000000000000000000000000000030000000000000030000080c70000003c00030000000c000000000000000000000000000000
def blue4 : Nat := 0x3000003030000000c0300fffff000033f33c03c30033000000c0000000c000000000000000000000
def forced5 : List (Fin 218 × Bool) := [(57,false),(77,false)]
def base6 := forced5 ++ base5
def red5 : Nat := 0xc00000000000000000000000000000000030000000000000030000000c30000003c000b0000000c040000000000000000000000000000
def blue5 : Nat := 0x3000003030000000c0300fffffc00c33f33c03c30033000000c0000000c000000000000000000000
def forced6 : List (Fin 218 × Bool) := [(99,true),(99,false)]
def base7 := forced6 ++ base6
def red6 : Nat := 0xc00000000000000000000000000000000030000000000000030000000c38000003c00030000000c000000000000000000000000000000
def blue6 : Nat := 0x3000003030000000c0300fffffc00c73f33c03c30c33000000cc000000c000000000000000000000
theorem closed7 : SolvedPins base7 := by
  intro c _ _ agrees
  have red : c 99 = true := agrees (99,true) (by decide +kernel)
  have blue : c 99 = false := agrees (99,false) (by decide +kernel)
  rw [red] at blue
  contradiction
theorem closed6 : SolvedPins base6 := closeAfterProbes 2 4 base6 forced6 red6 blue6 (by decide +kernel) (by decide +kernel) closed7
theorem closed5 : SolvedPins base5 := closeAfterProbes 2 5 base5 forced5 red5 blue5 (by decide +kernel) (by decide +kernel) closed6
theorem closed4 : SolvedPins base4 := closeAfterProbes 2 3 base4 forced4 red4 blue4 (by decide +kernel) (by decide +kernel) closed5
theorem closed3 : SolvedPins base3 := closeAfterProbes 1 5 base3 forced3 red3 blue3 (by decide +kernel) (by decide +kernel) closed4
theorem closed2 : SolvedPins base2 := closeAfterProbes 1 5 base2 forced2 red2 blue2 (by decide +kernel) (by decide +kernel) closed3
theorem closed1 : SolvedPins base1 := closeAfterProbes 1 3 base1 forced1 red1 blue1 (by decide +kernel) (by decide +kernel) closed2
theorem closed0 : SolvedPins base0 := closeAfterProbes 5 6 base0 forced0 red0 blue0 (by decide +kernel) (by decide +kernel) closed1
#print axioms closed0
end Green14Packed.Sweep.Iteration.ProbeRed86
