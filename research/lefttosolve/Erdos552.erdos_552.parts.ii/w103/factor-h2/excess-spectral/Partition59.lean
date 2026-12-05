import HighSlices
import Slices59LowA
import Slices59LowB
import Slices59Twelve
import Slices59MidA
import Slices59MidB
import Slices59MidC
import Slices59MidD
import Slices59UpperA
import Slices59UpperB
namespace Ramsey552.Partition59
open Rows59
theorem all_slices (a : Nat) (mem : a∈List.range 60) (lo : 3≤a) : testLargest a=true := by
  have hi := List.mem_range.mp mem
  match a with
  | 0 | 1 | 2 => omega
  | 3 => exact HighSlices.case3
  | 4 => exact Slices59LowA.case4
  | 5 => exact Slices59LowA.case5
  | 6 => exact Slices59LowA.case6
  | 7 => exact Slices59LowA.case7
  | 8 => exact Slices59LowA.case8
  | 9 => exact Slices59LowB.case9
  | 10 => exact Slices59LowB.case10
  | 11 => exact Slices59LowB.case11
  | 12 => exact Slices59Twelve.case12
  | 13 => exact Slices59MidA.case13
  | 14 => exact Slices59MidA.case14
  | 15 => exact Slices59MidA.case15
  | 16 => exact Slices59MidA.case16
  | 17 => exact Slices59MidB.case17
  | 18 => exact Slices59MidB.case18
  | 19 => exact Slices59MidB.case19
  | 20 => exact Slices59MidB.case20
  | 21 => exact Slices59MidC.case21
  | 22 => exact Slices59MidC.case22
  | 23 => exact Slices59MidC.case23
  | 24 => exact Slices59MidC.case24
  | 25 => exact Slices59MidD.case25
  | 26 => exact Slices59MidD.case26
  | 27 => exact Slices59MidD.case27
  | 28 => exact Slices59MidD.case28
  | 29 => exact Slices59MidD.case29
  | 30 => exact Slices59MidD.case30
  | 31 => exact Slices59MidD.case31
  | 32 => exact Slices59UpperA.case32
  | 33 => exact Slices59UpperA.case33
  | 34 => exact Slices59UpperA.case34
  | 35 => exact Slices59UpperA.case35
  | 36 => exact Slices59UpperA.case36
  | 37 => exact Slices59UpperA.case37
  | 38 => exact Slices59UpperA.case38
  | 39 => exact Slices59UpperA.case39
  | 40 => exact Slices59UpperB.case40
  | 41 => exact Slices59UpperB.case41
  | 42 => exact Slices59UpperB.case42
  | 43 => exact Slices59UpperB.case43
  | 44 => exact Slices59UpperB.case44
  | 45 => exact Slices59UpperB.case45
  | 46 => exact Slices59UpperB.case46
  | 47 => exact HighSlices.case47
  | 48 => exact HighSlices.case48
  | 49 => exact HighSlices.case49
  | 50 => exact HighSlices.case50
  | 51 => exact HighSlices.case51
  | 52 => exact HighSlices.case52
  | 53 => exact HighSlices.case53
  | 54 => exact HighSlices.case54
  | 55 => exact HighSlices.case55
  | 56 => exact HighSlices.case56
  | 57 => exact HighSlices.case57
  | 58 => exact HighSlices.case58
  | 59 => exact HighSlices.case59
  | n+60 => omega
theorem no_partition {xs : List Nat} (part : Part 59 59 xs) : rows xs=false :=
  from_split_certificate all_slices part
#print axioms all_slices
#print axioms no_partition
end Ramsey552.Partition59
