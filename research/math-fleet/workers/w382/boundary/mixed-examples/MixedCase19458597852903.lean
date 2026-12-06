import MixedLayers
import ForwardCap45

namespace Erdos142Interval90.Boundary.MixedCase19458597852903
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask
open Erdos142Interval90.Boundary Erdos142Interval90.Boundary.ExactPrefix
open Erdos142Interval90.Boundary.MixedTail
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem bound6003255w147744 : Bounded 6003255 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound6003255w672032 : Bounded 6003255 672032 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound6003255w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound6003259w147744 : Bounded 6003259 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound6003259w672032 : Bounded 6003259 672032 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound6003259w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7033703w147744 : Bounded 7033703 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound7033703w672032 : Bounded 7033703 672032 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound7033703w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7220461w147744 : Bounded 7220461 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound7220461w672032 : Bounded 7220461 672032 4 :=
  progression (a := 19) (d := 3) (by decide) (by decide) bound7220461w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7452855w147744 : Bounded 7452855 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound7452855w672032 : Bounded 7452855 672032 4 :=
  progression (a := 19) (d := 5) (by decide) (by decide) bound7452855w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7461431w147744 : Bounded 7461431 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound7461431w672032 : Bounded 7461431 672032 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound7461431w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7562603w147744 : Bounded 7562603 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound7562603w672032 : Bounded 7562603 672032 4 :=
  progression (a := 19) (d := 3) (by decide) (by decide) bound7562603w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7576119w147744 : Bounded 7576119 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound7576119w672032 : Bounded 7576119 672032 4 :=
  progression (a := 19) (d := 4) (by decide) (by decide) bound7576119w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7744743w540960 : Bounded 7744743 540960 4 :=
  cardinal (by decide +kernel)

private theorem bound7744743w672032 : Bounded 7744743 672032 4 :=
  progression (a := 17) (d := 5) (by decide) (by decide) bound7744743w540960 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7744749w147744 : Bounded 7744749 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound7744749w672032 : Bounded 7744749 672032 4 :=
  progression (a := 19) (d := 3) (by decide) (by decide) bound7744749w147744 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7744967w540960 : Bounded 7744967 540960 4 :=
  cardinal (by decide +kernel)

private theorem bound7744967w672032 : Bounded 7744967 672032 4 :=
  progression (a := 17) (d := 6) (by decide) (by decide) bound7744967w540960 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem bound7769799w655648 : Bounded 7769799 655648 4 :=
  cardinal (by decide +kernel)

private theorem bound7769799w147744 : Bounded 7769799 147744 4 :=
  cardinal (by decide +kernel)

private theorem bound7769799w672032 : Bounded 7769799 672032 4 :=
  progression (a := 14) (d := 5) (by decide) (by decide) bound7769799w655648 bound7769799w147744 (by decide +kernel) (by decide +kernel)

private theorem endLayer : Layer 14 672032 4 := by
  intro v free size
  have member := Erdos142Interval90.QuarterCatalogue.classified free (by omega : 14 ≤ count v 0 23)
  simp only [Erdos142Interval90.QuarterCatalogue.targets,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with m0 | m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8 | m9 | m10 | m11
  · rw [m0]; exact bound6003255w672032
  · rw [m1]; exact bound6003259w672032
  · rw [m2]; exact bound7033703w672032
  · rw [m3]; exact bound7220461w672032
  · rw [m4]; exact bound7452855w672032
  · rw [m5]; exact bound7461431w672032
  · rw [m6]; exact bound7562603w672032
  · rw [m7]; exact bound7576119w672032
  · rw [m8]; exact bound7744743w672032
  · rw [m9]; exact bound7744749w672032
  · rw [m10]; exact bound7744967w672032
  · rw [m11]; exact bound7769799w672032

private theorem first : Local 22 672032 5 :=
  ExactPrefix.verify_sound (by decide +kernel : ExactPrefix.verify 22 22 672032 5 = true)
private theorem origin_bits : allowed 19458597852903 = 672032 := by decide +kernel

theorem upper {s : Nat → Bool} (free : Free s 90) (origin : mask s 0 45 = 19458597852903) :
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

end Erdos142Interval90.Boundary.MixedCase19458597852903
