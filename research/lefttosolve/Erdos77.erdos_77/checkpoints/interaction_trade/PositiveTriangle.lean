import TriangleProfiles
import Mathlib.Tactic.Linarith

namespace Erdos77PositiveTriangle

open Erdos77TriangleProfiles

def otherRed : Six := ⟨false,true,true,true,true,false⟩
def badA : Six := ⟨true,false,true,false,true,false⟩
def badB : Six := ⟨false,true,false,true,false,true⟩

theorem only_good_red (T : Six) (h : (hitRed23 T && safeBlue23 T) = true) :
    T = red23 ∨ T = otherRed := by
  obtain ⟨a,b,c,d,e,f⟩ := T
  decide +revert

theorem bad_competitors :
    hitRed23 badA = true ∧ safeBlue23 badA = false ∧
    hitRed23 badB = true ∧ safeBlue23 badB = false := by decide

def one (u v f g : ℝ) : ℝ := u + v + f*g

/-- Strictly outpricing the two bad red competitors from a good outer matching
requires opposite signed differences greater than the respective middle prices.
A nonnegative one-term factorization forbids that pair of inequalities. -/
theorem impossible_differences (ua ub vx vy vz fa fb gx gy gz : ℝ)
    (hua : 0 ≤ ua) (hub : 0 ≤ ub) (hvy : 0 ≤ vy)
    (hfa : 0 ≤ fa) (hfb : 0 ≤ fb) (hx : 0 ≤ gx) (hy : 0 ≤ gy) (hz : 0 ≤ gz) :
    ¬ (one ub vz fb gz + one ua vy fa gy < one ua vz fa gz ∧
       one ua vx fa gx + one ub vy fb gy < one ub vx fb gx) := by
  rintro ⟨h₁, h₂⟩
  unfold one at h₁ h₂
  rcases le_total fa fb with h | h
  · have hz' := mul_le_mul_of_nonneg_right h hz
    have center := mul_nonneg hfa hy
    linarith only [h₁, hz', hub, hvy, center]
  · have hx' := mul_le_mul_of_nonneg_right h hx
    have center := mul_nonneg hfb hy
    linarith only [h₂, hx', hua, hvy, center]

def realCost (ua ub vx vy vz fa fb gx gy gz : ℝ) (T : Six) : ℝ :=
  (if T.ax then one ua vx fa gx else 0) + (if T.ay then one ua vy fa gy else 0) +
  (if T.az then one ua vz fa gz else 0) + (if T.bx then one ub vx fb gx else 0) +
  (if T.by_ then one ub vy fb gy else 0) + (if T.bz then one ub vz fb gz else 0)

/-- No good red hitter beats every bad red hitter under a single nonnegative
interaction, regardless of the choice of offsets and factors. -/
theorem no_one_positive (ua ub vx vy vz fa fb gx gy gz : ℝ)
    (hua : 0 ≤ ua) (hub : 0 ≤ ub) (hvy : 0 ≤ vy)
    (hfa : 0 ≤ fa) (hfb : 0 ≤ fb) (hx : 0 ≤ gx) (hy : 0 ≤ gy) (hz : 0 ≤ gz) :
    ¬ ∃ T : Six, (hitRed23 T && safeBlue23 T) = true ∧
      ∀ B : Six, (hitRed23 B = true ∧ safeBlue23 B = false) →
        realCost ua ub vx vy vz fa fb gx gy gz T <
          realCost ua ub vx vy vz fa fb gx gy gz B := by
  rintro ⟨T, hgood, beats⟩
  have hA := beats badA ⟨bad_competitors.1, bad_competitors.2.1⟩
  have hB := beats badB bad_competitors.2.2
  rcases only_good_red T hgood with h | h
  · subst T
    dsimp [realCost, red23, badA] at hA
    dsimp [realCost, red23, badB] at hB
    apply impossible_differences ua ub vx vy vz fa fb gx gy gz hua hub hvy hfa hfb hx hy hz
    constructor
    · linarith only [hA]
    · linarith only [hB]
  · subst T
    dsimp [realCost, otherRed, badA] at hA
    dsimp [realCost, otherRed, badB] at hB
    apply impossible_differences ua ub vz vy vx fa fb gz gy gx hua hub hvy hfa hfb hz hy hx
    constructor
    · linarith only [hA]
    · linarith only [hB]

/-- Two positive interactions with unit endpoint offsets. Their row factors
are (1,4) and (4,1), and their column factors are (4,1,1) and (1,1,4). -/
def twoCost (T : Six) : Nat :=
  charge T.ax (1+1+1*4+4*1) + charge T.ay (1+1+1*1+4*1) +
  charge T.az (1+1+1*1+4*4) + charge T.bx (1+1+4*4+1*1) +
  charge T.by_ (1+1+4*1+1*1) + charge T.bz (1+1+4*1+1*4)

theorem two_prices : twoCost red23 = 34 ∧ twoCost blue23 = 20 ∧
    twoCost badA = 36 ∧ twoCost badB = 36 := by decide

theorem two_positive_common (T : Six) :
    (hitRed23 T = true → T ≠ red23 → twoCost red23 < twoCost T) ∧
    (hitBlue23 T = true → T ≠ blue23 → twoCost blue23 < twoCost T) := by
  obtain ⟨a,b,c,d,e,f⟩ := T
  decide +revert

#print axioms only_good_red
#print axioms bad_competitors
#print axioms impossible_differences
#print axioms no_one_positive
#print axioms two_prices
#print axioms two_positive_common

end Erdos77PositiveTriangle
