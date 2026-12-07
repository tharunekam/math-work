prelude
import CyclicAnchors
import WrapAnchor262144Page0
import WrapAnchor262144Page8
import WrapAnchor262144Page16
import WrapAnchor262144Page24
import WrapAnchor262144Page32
import WrapAnchor262144Page40
import WrapAnchor262144Page48
import WrapAnchor262144Page56

namespace WrapAnchor262144
open Rule30PairSeparation (RuleLaw)
open Rule30CyclicAnchors

private theorem all_rows : Rows 0 64 :=
  (join (join (join page_0_8 page_8_16) (join page_16_24 page_24_32)) (join (join page_32_40 page_40_48) (join page_48_56 page_56_64)))

theorem anchors : Anchored 48 4096 64 stored :=
  ⟨by decide +kernel, by decide +kernel, fun b => (all_rows b.val (Nat.zero_le _) b.isLt).1⟩

/-- A sufficient finite exclusion at every positive circumference of the actual singleton orbit. -/
theorem only_two_classes (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀ z : Int, x 0 z = decide (z = 0)) (n : Nat) (pos : 0 < n)
    (agree : x n 0 = Rule30RingCount.ringRow (Rule30FirstWrap.singleWord n) n 0) :
    n % 524288 = 0 ∨ n % 524288 = 8 := by
  have base := Wrap4096.only_two_classes x ux seed n pos agree
  let m := n/2
  have eq : n=2*m := by dsimp [m]; omega
  let b := (m % 262144) / 4096
  let q := m / 262144
  let a := m % 4096
  have hb : b < 64 := by dsimp [b]; omega
  have decomp : m = q*(64*4096) + b*4096 + a := by dsimp [q,b,a]; omega
  have hA : a=0 ∨ a=4 := by dsimp [a]; omega
  by_cases zero : b=0
  · dsimp [b] at zero; omega
  · have exc := (all_rows b (Nat.zero_le _) hb).2.resolve_left zero
    have bad : rejected 48 24 a (stored b) = true := by
      rcases hA with h|h
      · rw [h]; exact exc.1
      · rw [h]; exact exc.2
    rw [eq] at agree
    exact False.elim ((rejection x ux seed 48 4096 64 24 stored anchors q b a m
      (by omega) (by decide) (by omega) (by omega) decomp bad) agree)

end WrapAnchor262144
#print axioms WrapAnchor262144.anchors
#print axioms WrapAnchor262144.only_two_classes
