import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination

namespace Erdos132.CircleFibers
open Finset
open scoped ComplexConjugate

private theorem product_of_dist {a b c d : ℂ} (h : dist a b=dist c d) :
    (a-b)*(conj a-conj b)=(c-d)*(conj c-conj d) := by
  simp only [dist_eq_norm] at h
  have p := congrArg (fun t : ℝ => t^2) h
  change ‖a-b‖^2=‖c-d‖^2 at p
  rw [Complex.sq_norm,Complex.sq_norm] at p
  simpa only [←Complex.mul_conj,map_sub] using congrArg Complex.ofReal p

private theorem direction {u v x y U V X Y : ℂ} (apart : u≠v)
    (first : (u-x)*(U-X)=(v-x)*(V-X))
    (second : (u-y)*(U-Y)=(v-y)*(V-Y)) :
    (y-x)*(U-X)-(Y-X)*(v-x)=0 := by
  have line : (Y-X)*(u-v)+(y-x)*(U-V)=0 := by linear_combination first-second
  have vanish : (u-v)*((y-x)*(U-X)-(Y-X)*(v-x))=0 := by
    linear_combination (y-x)*first-(v-x)*line
  exact (mul_eq_zero.mp vanish).resolve_left (sub_ne_zero.mpr apart)

/-- Three distinct points cannot lie simultaneously on two circles with different centers.
The two radii may be different. -/
theorem same_center {a b c x y : ℂ} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (axb : dist a x=dist b x) (axc : dist a x=dist c x)
    (ayb : dist a y=dist b y) (ayc : dist a y=dist c y) : x=y := by
  have first := direction ab (product_of_dist axb) (product_of_dist ayb)
  have second := direction ac (product_of_dist axc) (product_of_dist ayc)
  have vanish : (conj y-conj x)*(b-c)=0 := by linear_combination second-first
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_right (sub_ne_zero.mpr bc))
  simpa using congrArg (starRingEnd ℂ) eq.symm

/-- On a fixed finite circle, every distance from a different center has at most two sites. -/
theorem circle_fiber_le_two (H : Finset ℂ) {o x : ℂ} {R : ℝ} (off : o≠x)
    (circle : ∀ p∈H,dist p o=R) (r : ℝ) : (H.filter (fun p => dist p x=r)).card≤2 := by
  classical
  let S := H.filter (fun p => dist p x=r)
  change S.card≤2
  by_contra bad
  have full : 2<S.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<S.card by omega)
  have one := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(S.erase a).card by omega)
  have two := card_erase_of_mem hb
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<((S.erase a).erase b).card by omega)
  have ba := (mem_erase.mp hb).1
  have hbs := (mem_erase.mp hb).2
  obtain ⟨cb,hca⟩ := mem_erase.mp hc
  obtain ⟨ca,hcs⟩ := mem_erase.mp hca
  have atA := mem_filter.mp ha
  have atB := mem_filter.mp hbs
  have atC := mem_filter.mp hcs
  exact off (same_center ba.symm ca.symm cb.symm
    ((circle a atA.1).trans (circle b atB.1).symm)
    ((circle a atA.1).trans (circle c atC.1).symm)
    (atA.2.trans atB.2.symm) (atA.2.trans atC.2.symm))

end Erdos132.CircleFibers
#print axioms Erdos132.CircleFibers.same_center
#print axioms Erdos132.CircleFibers.circle_fiber_le_two
