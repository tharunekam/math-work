import Window33Screen
namespace Erdos142Interval90.Window33
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.PhysicalDecision.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def bank18x1 : Certificate := (.leaf [16,7,22])
private theorem bank18x1Ok : bank18x1.check intervalCaps 19 30169697579521 0 = true := by decide +kernel

theorem available18 (off : Nat) : Screen 30169697579521 off := finished off bank18x1 bank18x1Ok
#print axioms available18
end Erdos142Interval90.Window33
