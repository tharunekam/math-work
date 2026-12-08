import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.EquilateralFingerprint

abbrev Plane := ℝ × ℝ

def difference (p q : Plane) : Plane := (p.1 - q.1, p.2 - q.2)
def dot (p q : Plane) : ℝ := p.1 * q.1 + p.2 * q.2
def squared (p q : Plane) : ℝ := dot (difference p q) (difference p q)
def delta (a x y : Plane) : ℝ := squared a x - squared a y

private theorem squared_comm (a b : Plane) : squared a b = squared b a := by
  dsimp [squared, dot, difference]
  ring

private theorem determinant_zero (u v w : Plane) :
    dot u u * dot v v * dot w w + 2 * dot u v * dot u w * dot v w
      - dot u u * (dot v w)^2 - dot v v * (dot u w)^2
      - dot w w * (dot u v)^2 = 0 := by
  dsimp [dot]
  ring

private theorem equilateral_frame (u v w : Plane) (s : ℝ) (hs : s ≠ 0)
    (hu : dot u u = s) (hv : dot v v = s) (huv : 2 * dot u v = s) :
    3 * s * dot w w =
      4 * ((dot u w)^2 - dot u w * dot v w + (dot v w)^2) := by
  have half_uv : dot u v = s / 2 := by linarith only [huv]
  have det := determinant_zero u v w
  rw [hu, hv, half_uv] at det
  have factor : s * (3 * s * dot w w -
      4 * ((dot u w)^2 - dot u w * dot v w + (dot v w)^2)) = 0 := by
    linear_combination 4 * det
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left hs)

private theorem polarization (a b c : Plane) :
    2 * dot (difference b a) (difference c a) =
      squared a b + squared a c - squared b c := by
  dsimp [squared, dot, difference]
  ring

private theorem delta_difference (a b x y : Plane) :
    delta a x y - delta b x y = 2 * dot (difference b a) (difference x y) := by
  dsimp [delta, squared, dot, difference]
  ring

/-- A pair's squared distance is determined by the three spoke differences to
an equilateral base. The symmetric left side allows any common permutation of the pins. -/
theorem equilateral_fingerprint (a b c x y : Plane) (s : ℝ) (hs : s ≠ 0)
    (hab : squared a b = s) (hac : squared a c = s) (hbc : squared b c = s) :
    (delta a x y - delta b x y)^2 + (delta a x y - delta c x y)^2 +
      (delta b x y - delta c x y)^2 = 6 * s * squared x y := by
  have hu : dot (difference b a) (difference b a) = s :=
    (squared_comm b a).trans hab
  have hv : dot (difference c a) (difference c a) = s :=
    (squared_comm c a).trans hac
  have huv := polarization a b c
  rw [hab, hac, hbc] at huv
  have frame := equilateral_frame (difference b a) (difference c a)
    (difference x y) s hs hu hv (by linarith only [huv])
  have ab := delta_difference a b x y
  have ac := delta_difference a c x y
  have bc : delta b x y - delta c x y =
      2 * dot (difference c a) (difference x y) -
      2 * dot (difference b a) (difference x y) := by
    linarith only [ab, ac]
  rw [ab, ac, bc]
  change _ = 6 * s * dot (difference x y) (difference x y)
  linear_combination -2 * frame

/-- Switching the first two pins simultaneously on both spoke triples
preserves the distance between the observers. -/
theorem swap_base_preserves_distance (a b c x y u v : Plane) (s : ℝ)
    (hs : s ≠ 0) (hab : squared a b = s) (hac : squared a c = s)
    (hbc : squared b c = s)
    (hua : squared a u = squared b x) (hub : squared b u = squared a x)
    (huc : squared c u = squared c x)
    (hva : squared a v = squared b y) (hvb : squared b v = squared a y)
    (hvc : squared c v = squared c y) : squared x y = squared u v := by
  have first := equilateral_fingerprint a b c x y s hs hab hac hbc
  have second := equilateral_fingerprint a b c u v s hs hab hac hbc
  have du : delta a u v = delta b x y := by simp only [delta, hua, hva]
  have dv : delta b u v = delta a x y := by simp only [delta, hub, hvb]
  have dw : delta c u v = delta c x y := by simp only [delta, huc, hvc]
  rw [du, dv, dw] at second
  have eq : (6 * s) * (squared x y - squared u v) = 0 := by
    linear_combination -first + second
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) hs))

#print axioms equilateral_fingerprint
#print axioms swap_base_preserves_distance
end Erdos132.EquilateralFingerprint
