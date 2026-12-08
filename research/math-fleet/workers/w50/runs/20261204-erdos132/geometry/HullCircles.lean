import Mathlib

namespace Erdos132.HullCircles

abbrev Point := ℝ × ℝ

def sqdist (a x : Point) : ℝ := (x.1-a.1)^2 + (x.2-a.2)^2

def side (a b x : Point) : ℝ :=
  (b.1-a.1)*(x.2-a.2) - (b.2-a.2)*(x.1-a.1)

def projection (a b x : Point) : ℝ :=
  (b.1-a.1)*(x.1-a.1) + (b.2-a.2)*(x.2-a.2)

private theorem frame (a b x : Point) :
    projection a b x ^ 2 + side a b x ^ 2 = sqdist a b * sqdist a x := by
  unfold projection side sqdist
  ring

private theorem strict_sqdist {a b : Point} (hab : a ≠ b) : sqdist a b ≠ 0 := by
  intro h
  apply hab
  unfold sqdist at h
  apply Prod.ext
  · have h' : (b.1-a.1)*(b.1-a.1) = 0 := by
      nlinarith only [h, sq_nonneg (b.1-a.1), sq_nonneg (b.2-a.2)]
    rcases mul_eq_zero.mp h' with e | e <;> linarith
  · have h' : (b.2-a.2)*(b.2-a.2) = 0 := by
      nlinarith only [h, sq_nonneg (b.1-a.1), sq_nonneg (b.2-a.2)]
    rcases mul_eq_zero.mp h' with e | e <;> linarith

private theorem same_sign_square {s t : ℝ} (h : s^2=t^2) (hs : 0 ≤ s*t) : s=t := by
  have hzero : (s-t)*(s+t)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hzero with h1 | h2
  · linarith
  · have ht : t = -s := by linarith
    subst t
    have h' : s*s=0 := by nlinarith only [hs, sq_nonneg s]
    rcases mul_eq_zero.mp h' with e | e <;> simp [e]

/-- Distances from two distinct anchors uniquely determine a site in a fixed
closed half-plane bounded by their line, including sites on the line. -/
theorem two_circles_one_side {a b x y : Point} (hab : a ≠ b)
    (ha : sqdist a x = sqdist a y) (hb : sqdist b x = sqdist b y)
    (hs : 0 ≤ side a b x * side a b y) : x = y := by
  have hp : projection a b x = projection a b y := by
    unfold sqdist at ha hb
    unfold projection
    nlinarith only [ha, hb]
  have hf := frame a b x
  rw [hp, ha] at hf
  have hs' : side a b x = side a b y := same_sign_square
    (by linarith only [hf, frame a b y]) hs
  have hnorm := strict_sqdist hab
  have hx : sqdist a b * (x.1-y.1) = 0 := by
    unfold sqdist
    unfold projection at hp
    unfold side at hs'
    linear_combination (b.1-a.1)*hp - (b.2-a.2)*hs'
  have hy : sqdist a b * (x.2-y.2) = 0 := by
    unfold sqdist
    unfold projection at hp
    unfold side at hs'
    linear_combination (b.2-a.2)*hp + (b.1-a.1)*hs'
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hnorm))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hnorm))

/-- Squared distance is strictly below the largest endpoint value on an open
segment.  This eliminates nonvertices in the first convex layer for a diameter
and gives the strict comparison used when peeling further distance levels. -/
theorem segment_strict {a b q : Point} {t R : ℝ} (hab : a ≠ b)
    (ht : 0 < t) (hu : t < 1) (ha : sqdist q a ≤ R) (hb : sqdist q b ≤ R) :
    sqdist q ((1-t)*a.1+t*b.1, (1-t)*a.2+t*b.2) < R := by
  have hn : 0 < sqdist a b := lt_of_le_of_ne
    (by unfold sqdist; positivity) (Ne.symm (strict_sqdist hab))
  have hid : sqdist q ((1-t)*a.1+t*b.1, (1-t)*a.2+t*b.2) =
      (1-t)*sqdist q a + t*sqdist q b - t*(1-t)*sqdist a b := by
    unfold sqdist
    dsimp
    ring
  rw [hid]
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-t by linarith)
  have h2 := mul_le_mul_of_nonneg_left hb (le_of_lt ht)
  have h3 : 0 < t*(1-t)*sqdist a b :=
    mul_pos (mul_pos ht (by linarith)) hn
  nlinarith only [h1,h2,h3]

#print axioms two_circles_one_side
#print axioms segment_strict
end Erdos132.HullCircles
