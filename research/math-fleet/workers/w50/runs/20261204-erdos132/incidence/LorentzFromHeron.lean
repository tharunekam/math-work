import LorentzRarity
import Mathlib.Analysis.Real.Sqrt

namespace Erdos132.LorentzFromHeron
open Finset
open Erdos132.CollinearRare (Plane)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- A negative conjugate Heron determinant gives real null coordinates.
The input s records transformed squared lengths and need only preserve
equality of actual distances with a common endpoint. -/
noncomputable def model {A : Finset Plane} (s : Plane → Plane → ℝ) (D H : ℝ)
    (X Y : Plane → ℝ) (base : 0<D) (negative : H<0)
    (positive : ∀ x ∈ A, ∀ y ∈ A, x≠y → 0<s x y)
    (same : ∀ o ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist o a=dist o b → s o a=s o b)
    (frame : ∀ x ∈ A, ∀ y ∈ A, 4*D*H*s x y=H*(X x-X y)^2+(Y x-Y y)^2) :
    LorentzRarity.Model A := by
  let t := Real.sqrt (-H)
  let f := fun x => t*X x+Y x
  let g := fun x => t*X x-Y x
  have root : t^2=-H := Real.sq_sqrt (neg_nonneg.mpr negative.le)
  have factor : 0< -4*D*H := by
    have val := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) base) (neg_pos.mpr negative)
    linarith only [val]
  have energy (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) :
      LorentzOrder.value f g x y=(-4*D*H)*s x y := calc
    _ = t^2*(X x-X y)^2-(Y x-Y y)^2 := by unfold LorentzOrder.value; dsimp [f,g]; ring
    _ = _ := by rw [root]; linarith only [frame x hx y hy]
  refine {left := f, right := g, positive := ?_, equal := ?_}
  · intro x hx y hy ne
    rw [energy x hx y hy]
    exact mul_pos factor (positive x hx y hy ne)
  · intro o ho a ha b hb eq
    rw [energy o ho a ha,energy o ho b hb,same o ho a ha b hb eq]

/-- A negative conjugate cannot occur in any all-positive squared-distance
realization admitting a frequently occurring length. -/
theorem nonnegative_of_frequent {A : Finset Plane} (s : Plane → Plane → ℝ) (D H : ℝ)
    (X Y : Plane → ℝ) (base : 0<D)
    (positive : ∀ x ∈ A, ∀ y ∈ A, x≠y → 0<s x y)
    (same : ∀ o ∈ A, ∀ a ∈ A, ∀ b ∈ A, dist o a=dist o b → s o a=s o b)
    (frame : ∀ x ∈ A, ∀ y ∈ A, 4*D*H*s x y=H*(X x-X y)^2+(Y x-Y y)^2)
    (d : ℝ) (frequent : A.card<pairMultiplicity A d) : 0≤H := by
  by_contra! negative
  have bound := (model s D H X Y base negative positive same frame).multiplicity_le_pred d
  omega

end Erdos132.LorentzFromHeron

#print axioms Erdos132.LorentzFromHeron.model
#print axioms Erdos132.LorentzFromHeron.nonnegative_of_frequent
