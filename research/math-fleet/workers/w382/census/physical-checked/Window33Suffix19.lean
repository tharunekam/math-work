import Window33Screen
namespace Erdos142Interval90.Window33
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.PhysicalDecision.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def bank19x1 : Certificate := (.leaf [18,4,23])
private theorem bank19x1Ok : bank19x1.check intervalCaps 19 32677034834176 0 = true := by decide +kernel

theorem available19 (off : Nat) : Screen 32677034834176 off := finished off bank19x1 bank19x1Ok
#print axioms available19
end Erdos142Interval90.Window33
