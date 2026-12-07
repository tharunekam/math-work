module
prelude
public import TrueSumIntervals
@[expose] public section
namespace Erdos41.ThreeLiteralIntervalBuffers
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def row20 : List Nat := [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
theorem rank20 : Nonempty (TrueIntervalCarry.Buffer (fun x => x∈row20) 7722 2485 6) :=
  TrueSumIntervals.buffer row20 6 2485 7722 (by decide +kernel)

def row19 : List Nat := [0,3,8,26,43,107,210,375,506,571,723,1543,1833,2474,3049,3750,4539,5329,6169]
theorem rank19 : Nonempty (TrueIntervalCarry.Buffer (fun x => x∈row19) 6169 530 6) :=
  TrueSumIntervals.buffer row19 6 530 6169 (by decide +kernel)

def row16 : List Nat := [0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714]
theorem rank16 : Nonempty (TrueIntervalCarry.Buffer (fun x => x∈row16) 2714 278 6) :=
  TrueSumIntervals.buffer row16 6 278 2714 (by decide +kernel)
end Erdos41.ThreeLiteralIntervalBuffers
#print axioms Erdos41.ThreeLiteralIntervalBuffers.rank20
#print axioms Erdos41.ThreeLiteralIntervalBuffers.rank19
#print axioms Erdos41.ThreeLiteralIntervalBuffers.rank16
