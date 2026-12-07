prelude
import CyclicAnchors
import WrapAnchor2097152Page0
import WrapAnchor2097152Page16
import WrapAnchor2097152Page32
import WrapAnchor2097152Page48
import WrapAnchor2097152Page64
import WrapAnchor2097152Page80
import WrapAnchor2097152Page96
import WrapAnchor2097152Page112
import WrapAnchor2097152Page128
import WrapAnchor2097152Page144
import WrapAnchor2097152Page160
import WrapAnchor2097152Page176
import WrapAnchor2097152Page192
import WrapAnchor2097152Page208
import WrapAnchor2097152Page224
import WrapAnchor2097152Page240
import WrapAnchor2097152Page256
import WrapAnchor2097152Page272
import WrapAnchor2097152Page288
import WrapAnchor2097152Page304
import WrapAnchor2097152Page320
import WrapAnchor2097152Page336
import WrapAnchor2097152Page352
import WrapAnchor2097152Page368
import WrapAnchor2097152Page384
import WrapAnchor2097152Page400
import WrapAnchor2097152Page416
import WrapAnchor2097152Page432
import WrapAnchor2097152Page448
import WrapAnchor2097152Page464
import WrapAnchor2097152Page480
import WrapAnchor2097152Page496

namespace WrapAnchor2097152
open Rule30PairSeparation (RuleLaw)
open Rule30CyclicAnchors

private theorem all_rows : Rows 0 512 :=
  (join (join (join (join (join page_0_16 page_16_32) (join page_32_48 page_48_64)) (join (join page_64_80 page_80_96) (join page_96_112 page_112_128))) (join (join (join page_128_144 page_144_160) (join page_160_176 page_176_192)) (join (join page_192_208 page_208_224) (join page_224_240 page_240_256)))) (join (join (join (join page_256_272 page_272_288) (join page_288_304 page_304_320)) (join (join page_320_336 page_336_352) (join page_352_368 page_368_384))) (join (join (join page_384_400 page_400_416) (join page_416_432 page_432_448)) (join (join page_448_464 page_464_480) (join page_480_496 page_496_512)))))

set_option maxRecDepth 12000 in
theorem anchors : Anchored 54 4096 512 stored :=
  ⟨by decide +kernel, by decide +kernel, fun b => (all_rows b.val (Nat.zero_le _) b.isLt).1⟩

/-- A sufficient finite exclusion at every positive circumference of the actual singleton orbit. -/
theorem only_two_classes (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀ z : Int, x 0 z = decide (z = 0)) (n : Nat) (pos : 0 < n)
    (agree : x n 0 = Rule30RingCount.ringRow (Rule30FirstWrap.singleWord n) n 0) :
    n % 4194304 = 0 ∨ n % 4194304 = 8 := by
  have base := Wrap4096.only_two_classes x ux seed n pos agree
  let m := n/2
  have eq : n=2*m := by dsimp [m]; omega
  let b := (m % 2097152) / 4096
  let q := m / 2097152
  let a := m % 4096
  have hb : b < 512 := by dsimp [b]; omega
  have decomp : m = q*(512*4096) + b*4096 + a := by dsimp [q,b,a]; omega
  have hA : a=0 ∨ a=4 := by dsimp [a]; omega
  by_cases zero : b=0
  · dsimp [b] at zero; omega
  · have exc := (all_rows b (Nat.zero_le _) hb).2.resolve_left zero
    have bad : rejected 54 27 a (stored b) = true := by
      rcases hA with h|h
      · rw [h]; exact exc.1
      · rw [h]; exact exc.2
    rw [eq] at agree
    exact False.elim ((rejection x ux seed 54 4096 512 27 stored anchors q b a m
      (by omega) (by decide) (by omega) (by omega) decomp bad) agree)

end WrapAnchor2097152
#print axioms WrapAnchor2097152.anchors
#print axioms WrapAnchor2097152.only_two_classes
