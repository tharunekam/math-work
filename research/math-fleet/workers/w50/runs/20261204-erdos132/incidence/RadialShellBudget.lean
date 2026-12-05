import RotationRadialPalettes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.RadialShellBudget

open Finset Erdos132.RotationRadialPalettes
open Erdos132.GenericRotationSpectrum (signature signatures)
open scoped Classical ComplexConjugate BigOperators

/-- Sites on the circle of radius r about the template center. -/
noncomputable def shell (A : Finset ℂ) (r : ℝ) : Finset ℂ := A.filter (fun a => ‖a‖=r)

/-- Signature fibers over unordered pairs of radii. The sum and product
determine the unordered pair, including a repeated radius. -/
noncomputable def block (A B : Finset ℂ) (z : ℝ × ℝ) : Finset (ℝ × ℂ) :=
  (signatures A B).filter (fun q => radialView q=z)

noncomputable def keys (A B : Finset ℂ) : Finset (ℝ × ℝ) :=
  (levels A ×ˢ levels B).image sumProduct

/-- Take the largest occupied shell from either participating orientation of
an unordered radial pair. An unavailable reversed orientation contributes zero. -/
noncomputable def weight (A B : Finset ℂ) (z : ℝ × ℝ) : ℕ :=
  ((levels A ×ˢ levels B).filter (fun p => sumProduct p=z)).sup
    (fun p => max (shell A p.1).card (shell B p.2).card)

theorem signature_partition (A B : Finset ℂ) :
    (signatures A B).card = ∑ z ∈ keys A B, (block A B z).card := by
  unfold keys block
  rw [radial_image]
  exact card_eq_sum_card_image _ _

private theorem left_injective {b : ℂ} (hb : b≠0) :
    Function.Injective (fun a : ℂ => signature (a,b)) := by
  intro a c same
  have common : b*conj a=b*conj c := congrArg Prod.snd same
  have eq := mul_left_cancel₀ hb common
  simpa using congrArg (fun z : ℂ => conj z) eq

private theorem right_injective {a : ℂ} (ha : a≠0) :
    Function.Injective (fun b : ℂ => signature (a,b)) := by
  intro b d same
  have common : b*conj a=d*conj a := congrArg Prod.snd same
  exact mul_right_cancel₀ (by simpa using ha : conj a≠0) common

/-- Every realized ordered radial pair contributes at least the larger
of its two shell occupancies to the corresponding unordered signature fiber. -/
theorem ordered_lower {A B : Finset ℂ} (nonA : ∀ a∈A,a≠0) (nonB : ∀ b∈B,b≠0)
    {r s : ℝ} (hr : r∈levels A) (hs : s∈levels B) :
    max (shell A r).card (shell B s).card ≤ (block A B (sumProduct (r,s))).card := by
  obtain ⟨a,ha,ar⟩ := mem_image.mp hr
  obtain ⟨b,hb,bs⟩ := mem_image.mp hs
  apply max_le
  · have maps : (shell A r).image (fun x => signature (x,b)) ⊆ block A B (sumProduct (r,s)) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨inA,xr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem signature (mem_product.mpr ⟨inA,hb⟩),
        by rw [radial_view,xr,bs]⟩
    exact (card_image_of_injective _ (left_injective (nonB b hb))).symm.le.trans (card_le_card maps)
  · have maps : (shell B s).image (fun y => signature (a,y)) ⊆ block A B (sumProduct (r,s)) := by
      intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      obtain ⟨inB,ys⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem signature (mem_product.mpr ⟨ha,inB⟩),
        by rw [radial_view,ar,ys]⟩
    exact (card_image_of_injective _ (right_injective (nonA a ha))).symm.le.trans (card_le_card maps)

theorem weight_le_block (A B : Finset ℂ) (nonA : ∀ a∈A,a≠0) (nonB : ∀ b∈B,b≠0) (z : ℝ × ℝ) :
    weight A B z ≤ (block A B z).card := by
  unfold weight
  apply Finset.sup_le
  rintro ⟨r,s⟩ h
  obtain ⟨pair,same⟩ := mem_filter.mp h
  obtain ⟨hr,hs⟩ := mem_product.mp pair
  rw [← same]
  exact ordered_lower nonA nonB hr hs

/-- The exact radial-fiber partition adds independent per-shell bounds.
No separation or ordering hypothesis is needed for the palettes. -/
theorem sum_le_signatures (A B : Finset ℂ) (nonA : ∀ a∈A,a≠0) (nonB : ∀ b∈B,b≠0) :
    (∑ z ∈ keys A B, weight A B z) ≤ (signatures A B).card := by
  rw [signature_partition]
  exact Finset.sum_le_sum (fun z _ => weight_le_block A B nonA nonB z)

end Erdos132.RadialShellBudget

#print axioms Erdos132.RadialShellBudget.signature_partition
#print axioms Erdos132.RadialShellBudget.ordered_lower
#print axioms Erdos132.RadialShellBudget.weight_le_block
#print axioms Erdos132.RadialShellBudget.sum_le_signatures
