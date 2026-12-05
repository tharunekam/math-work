import ThreeStandalone
import SevenFiniteFinish

/-! Connect the independently certified arithmetic witnesses to the three-class
formalization of @ordinarybob's homogeneous palette construction. -/
namespace EricksonSevenFinite
open Erickson.Homogeneous
open Erickson.Homogeneous.Three
open OMA.S_opg_exact_colorings_of_graphs

private def mode : Nat → Mode
  | 0 => .off
  | 1 => .shared
  | _+2 => .unique

private theorem counted (k n : Nat) : (mode k).count n = pick k n := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change (if 0 < n then 1 else 0) = min n 1
      cases n with
      | zero => decide
      | succ n => simp [Nat.min_eq_right (show 1 ≤ n+1 by omega)]
    | succ k => simp [mode,Mode.count,pick]

private def decode (w : EricksonSevenFinite.Modes) : Modes3 :=
  ⟨mode w.aa,mode w.atail,mode w.bb,mode w.btail,mode w.dd,mode w.dtail,
    mode w.ab,mode w.ad,mode w.bd⟩

private theorem decodes (w : EricksonSevenFinite.Modes) (a b d : Nat) :
    (decode w).mass a b d = mass w a b d := by
  simp only [decode,Modes3.mass,Nat.choose_two_right,counted,mass]
  omega

theorem homogeneous_avoids {w : Template} {c m : Nat} (h : Fits w c m) : ¬ P c m := by
  obtain ⟨room,whole,skip⟩ := h
  apply homogeneous3 (decode w.modes) room
  · simpa only [decodes] using whole
  · intro x y z
    simpa only [decodes] using skip x.val (Nat.le_of_lt_succ x.isLt) y.val (Nat.le_of_lt_succ y.isLt) z.val (Nat.le_of_lt_succ z.isLt)

theorem finite_residual_avoids {c m : Nat} (bound : c<208) (need : required c m = true) :
    ¬ P c m := by
  obtain ⟨w,hw⟩ := finite_residual bound need
  exact homogeneous_avoids hw

#print axioms finite_residual_avoids
end EricksonSevenFinite
