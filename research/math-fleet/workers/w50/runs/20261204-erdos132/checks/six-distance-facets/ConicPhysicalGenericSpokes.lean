import ConicGenericMeasuredChart
import ConicOriginalSpokeDigit
import PhysicalConicObserverSoundness

namespace Erdos132.ConicGeneric
open Erdos132.ConicSpokes (normForm)
open Erdos132.ConicFrame (Diagram xrow yrow hue)
open Erdos132.ConicForest (wordKey original_digit)
open Erdos132.RealRootCover (val val_scale val_mul)
open Erdos132.PlanarGram (Plane sqDist)

/-- All extra physical sites use one positive sixth radius after normalization.
The uniform normalization preserves inequality with every one of the old hues. -/
theorem physical_measures (C : Diagram) (p : Nat → Plane) (r X Y : Nat → ℝ)
    (t s : ℝ) (side : 0<s) (den : val t C.common≠0) (pos : 0<r 5)
    (distinct : ∀ h,h<5 → r 5≠r h)
    (lengths : ∀ h,h<5 → val t (hue C h)=val t C.common*(r h/s))
    (pins : ∀ n,n<7 → val t (xrow C n)=X n ∧ val t (yrow C n)=Y n)
    (metric : ∀ i j,normForm (X i-X j) (Y i-Y j)=9*(val t C.common)^2*(sqDist (p i) (p j)/s)) :
    ∃ z : ℝ,0<z ∧ (∀ h,h<5 → z≠val t (radius C h)) ∧
      ∀ b (labels : Nat → Nat),(∀ i,i<7 → labels i<6) →
        (∀ i,i<7 → sqDist (p b) (p i)=r (labels i)) →
        Measures C (wordKey labels) t z (X b) (Y b) := by
  let factor:=9*(val t C.common)^2/s
  have positive : 0<factor:=div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero den)) side
  have old (h : Nat) (hh : h<5) : val t (radius C h)=factor*r h := by
    rw [radius,val_scale,val_mul,lengths h hh]
    dsimp only [factor]
    push_cast
    ring
  refine ⟨factor*r 5,mul_pos positive pos,?_,?_⟩
  · intro h hh eq
    rw [old h hh] at eq
    exact distinct h hh (mul_left_cancel₀ (ne_of_gt positive) eq)
  · intro b labels bounds observed n hn
    have digit : label (wordKey labels) n=labels n:=original_digit labels bounds n hn
    rw [digit,(pins n hn).1,(pins n hn).2,metric,observed n hn]
    by_cases upper : labels n=5
    · rw [if_pos upper,upper]
      dsimp only [factor]
      ring
    · rw [if_neg upper,old (labels n) (by have h:=bounds n hn; omega)]
      dsimp only [factor]
      ring

end Erdos132.ConicGeneric
#print axioms Erdos132.ConicGeneric.physical_measures
