import ScaledTrilateration
import Mathlib

namespace Erdos132.ObserverProfile

open Finset Erdos132.PlanarGram Erdos132.ScaledTrilateration
open scoped Classical

/-- Three marked squared distances identify a site when the marked area is nonzero. -/
theorem unique {a b c x y : Plane}
    (area : areaFactor (sqDist a b) (sqDist a c) (sqDist b c) ≠ 0)
    (ha : sqDist a x = sqDist a y)
    (hb : sqDist b x = sqDist b y)
    (hc : sqDist c x = sqDist c y) : x = y := by
  have mixed := scaled_spoke a b c x y
  have self := scaled_spoke a b c x x
  rw [← ha, ← hb, ← hc] at mixed
  have zero : areaFactor (sqDist a b) (sqDist a c) (sqDist b c) * sqDist x y = 0 := by
    simpa [sqDist] using mixed.trans self.symm
  have distance := (mul_eq_zero.mp zero).resolve_left area
  change dist x y ^ 2 = 0 at distance
  rw [pow_two] at distance
  rcases mul_eq_zero.mp distance with h | h
  · exact dist_eq_zero.mp h
  · exact dist_eq_zero.mp h

/-- Every finite bank of three-spoke profiles bounds the number of physical sites. -/
theorem card_le {S : Finset Plane} (pins : Fin 3 → Plane)
    (area : areaFactor (sqDist (pins 0) (pins 1))
      (sqDist (pins 0) (pins 2)) (sqDist (pins 1) (pins 2)) ≠ 0)
    (profiles : Finset (Fin 3 → ℝ))
    (covered : ∀ x ∈ S, (fun i => sqDist (pins i) x) ∈ profiles) :
    S.card ≤ profiles.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x i => sqDist (pins i) x)
  · exact covered
  · intro x hx y hy same
    exact unique area (congrFun same 0) (congrFun same 1) (congrFun same 2)

/-- A nine-site core with at most three outside profiles has total order at most twelve. -/
theorem nine_core_bound {B C : Finset Plane}
    (sub : C ⊆ B) (nine : C.card = 9) (pins : Fin 3 → Plane)
    (area : areaFactor (sqDist (pins 0) (pins 1))
      (sqDist (pins 0) (pins 2)) (sqDist (pins 1) (pins 2)) ≠ 0)
    (profiles : Finset (Fin 3 → ℝ)) (few : profiles.card ≤ 3)
    (covered : ∀ x ∈ B \ C, (fun i => sqDist (pins i) x) ∈ profiles) :
    B.card ≤ 12 := by
  have outside := card_le pins area profiles covered
  have partition := Finset.card_sdiff_add_card_eq_card sub
  omega

end Erdos132.ObserverProfile

#print axioms Erdos132.ObserverProfile.unique
#print axioms Erdos132.ObserverProfile.card_le
#print axioms Erdos132.ObserverProfile.nine_core_bound
