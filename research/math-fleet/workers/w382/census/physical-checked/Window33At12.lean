import Window33Screen
import Window33Suffix18
import Window33Suffix19
namespace Erdos142Interval90.Window33
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.PhysicalDecision.Checked
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem seed12x0 : Screen (OnWindow 12 7350354871) (OffWindow 12 7350354871) :=
  (reject 30107053551616 5077318533120 (by decide +kernel))
private theorem seed12x1 : Screen (OnWindow 12 7365648823) (OffWindow 12 7365648823) :=
  (branch (j := 0) (by decide) (reject 30169697579008 5014674505729 (by decide +kernel)) (branch (j := 9) (by decide) (reject 30169697579009 5014674506240 (by decide +kernel)) (available18 5014674505728)))
private theorem seed12x2 : Screen (OnWindow 12 7969628599) (OffWindow 12 7969628599) :=
  (reject 32643598741504 2540773343232 (by decide +kernel))
private theorem seed12x3 : Screen (OnWindow 12 7970144695) (OffWindow 12 7970144695) :=
  (reject 32645712670720 2538659414016 (by decide +kernel))
private theorem seed12x4 : Screen (OnWindow 12 7970144731) (OffWindow 12 7970144731) :=
  (reject 32645712818176 2538659266560 (by decide +kernel))
private theorem seed12x5 : Screen (OnWindow 12 7977791707) (OffWindow 12 7977791707) :=
  (branch (j := 8) (by decide) (reject 32677034831872 2507337253120 (by decide +kernel)) (branch (j := 11) (by decide) (reject 32677034832128 2507337254912 (by decide +kernel)) (available19 2507337252864)))
theorem window12 : Recognised 12 := by
  intro v member
  simp only [Dense33.targets,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h | h | h | h | h | h
  · subst v; exact seed12x0
  · subst v; exact seed12x1
  · subst v; exact seed12x2
  · subst v; exact seed12x3
  · subst v; exact seed12x4
  · subst v; exact seed12x5
theorem sparseFront {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 21)
    (sparse : count s 0 12 ≤ 2) : count s 0 90 ≤ 40 := by
  have cut : count s 0 45 = count s 0 12 + count s 12 33 := count_append s 0 12 33
  exact apply_window (a:=12) (by decide) window12 free size (by omega)
#print axioms sparseFront
end Erdos142Interval90.Window33
