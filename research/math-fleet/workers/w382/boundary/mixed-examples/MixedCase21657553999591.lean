import MixedLayers
import ForwardCap45

namespace Erdos142Interval90.Boundary.MixedCase21657553999591
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask
open Erdos142Interval90.Boundary Erdos142Interval90.Boundary.ExactPrefix
open Erdos142Interval90.Boundary.MixedTail
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem bound6003255w131872 : Bounded 6003255 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound6003255w656160 : Bounded 6003255 656160 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound6003255w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound6003259w131872 : Bounded 6003259 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound6003259w656160 : Bounded 6003259 656160 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound6003259w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7033703w131872 : Bounded 7033703 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound7033703w656160 : Bounded 7033703 656160 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound7033703w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7220461w131872 : Bounded 7220461 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound7220461w656160 : Bounded 7220461 656160 4 :=
  progression (a := 19) (d := 3) (by decide) (by decide) bound7220461w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7452855w131872 : Bounded 7452855 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound7452855w656160 : Bounded 7452855 656160 4 :=
  progression (a := 19) (d := 5) (by decide) (by decide) bound7452855w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7461431w131872 : Bounded 7461431 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound7461431w656160 : Bounded 7461431 656160 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound7461431w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7562603w131872 : Bounded 7562603 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound7562603w656160 : Bounded 7562603 656160 4 :=
  progression (a := 19) (d := 3) (by decide) (by decide) bound7562603w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7576119w131872 : Bounded 7576119 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound7576119w656160 : Bounded 7576119 656160 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound7576119w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7744743w525088 : Bounded 7744743 525088 4 :=
  cardinal (by decide +kernel)

private theorem bound7744743w656160 : Bounded 7744743 656160 4 :=
  progression (a := 17) (d := 5) (by decide) (by decide) bound7744743w525088 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7744749w131872 : Bounded 7744749 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound7744749w656160 : Bounded 7744749 656160 4 :=
  progression (a := 19) (d := 3) (by decide) (by decide) bound7744749w131872 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7744967w525088 : Bounded 7744967 525088 4 :=
  cardinal (by decide +kernel)

private theorem bound7744967w656160 : Bounded 7744967 656160 4 :=
  progression (a := 17) (d := 6) (by decide) (by decide) bound7744967w525088 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7769799w655648 : Bounded 7769799 655648 4 :=
  cardinal (by decide +kernel)

private theorem bound7769799w131872 : Bounded 7769799 131872 4 :=
  cardinal (by decide +kernel)

private theorem bound7769799w656160 : Bounded 7769799 656160 4 :=
  progression (a := 9) (d := 10) (by decide) (by decide) bound7769799w655648 bound7769799w131872 (by decide +kernel) (by decide +kernel)

private theorem endLayer : Layer 14 656160 4 := by
  intro v free size
  have member := Erdos142Interval90.QuarterCatalogue.classified free (by omega : 14 ≤ count v 0 23)
  simp only [Erdos142Interval90.QuarterCatalogue.targets,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with m0 | m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8 | m9 | m10 | m11
  · rw [m0]; exact bound6003255w656160
  · rw [m1]; exact bound6003259w656160
  · rw [m2]; exact bound7033703w656160
  · rw [m3]; exact bound7220461w656160
  · rw [m4]; exact bound7452855w656160
  · rw [m5]; exact bound7461431w656160
  · rw [m6]; exact bound7562603w656160
  · rw [m7]; exact bound7576119w656160
  · rw [m8]; exact bound7744743w656160
  · rw [m9]; exact bound7744749w656160
  · rw [m10]; exact bound7744967w656160
  · rw [m11]; exact bound7769799w656160

private theorem first : Local 22 656160 5 :=
  ExactPrefix.verify_sound (by decide +kernel : ExactPrefix.verify 22 22 656160 5 = true)
private theorem origin_bits : allowed 21657553999591 = 656160 := by decide +kernel

theorem upper {s : Nat → Bool} (free : Free s 90) (origin : mask s 0 45 = 21657553999591) :
    count s 0 90 ≤ 40 := by
  have size : count s 0 45 = 22 := ExactPrefix.count_from_mask origin (by decide +kernel)
  have front : Local 22 (allowed (mask s 0 45)) 5 := by
    rw [origin, origin_bits]; exact first
  have layers (n : Nat) (lo : 14 ≤ n) (hi : n ≤ 14) :
      Layer n (allowed (mask s 0 45)) (19 - n - 1) := by
    have h : n = 14 := by omega
    subst n
    rw [origin, origin_bits]
    exact endLayer
  have bounded := layered_bound (threshold := 19) (lower := 14) (frontMax := 5) ForwardCap45.all
    (by decide +kernel) free (by decide) (by decide) front layers
  omega

end Erdos142Interval90.Boundary.MixedCase21657553999591
