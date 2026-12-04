import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Refinement of finite residue distributions

The orthogonal decomposition and Cauchy bound hold for arbitrary finite weighted partitions.
For uniform fine residues modulo `L`, take weight `1/L`; for a selected zero residue modulo
`q`, its total weight is `1/q`.
-/

namespace Erdos41.ResidueEnergy

open Finset

variable {ι κ : Type*} [DecidableEq κ]

/-- The square error between a fine density and its weighted mean on coarser fibers
is the increment of their quadratic energies. Weights may vanish on an entire fiber. -/
theorem refinement_identity (s : Finset ι) (t : Finset κ) (π : ι → κ)
    (w f : ι → ℝ) (g : κ → ℝ) (hmap : ∀ x ∈ s, π x ∈ t)
    (hmean : ∀ y ∈ t, (∑ x ∈ s.filter (fun x => π x = y), w x * f x) =
      (∑ x ∈ s.filter (fun x => π x = y), w x) * g y) :
    (∑ x ∈ s, w x * (f x - g (π x))^2) =
      (∑ x ∈ s, w x * (f x)^2) - ∑ x ∈ s, w x * (g (π x))^2 := by
  have hcross : (∑ x ∈ s, w x * f x * g (π x)) = ∑ x ∈ s, w x * (g (π x))^2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun x => w x * f x * g (π x)),
      ← Finset.sum_fiberwise_of_maps_to hmap (fun x => w x * (g (π x))^2)]
    apply Finset.sum_congr rfl
    intro y hy
    let u := s.filter (fun x => π x = y)
    calc
      (∑ x ∈ u, w x * f x * g (π x)) = (∑ x ∈ u, w x * f x) * g y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      _ = (∑ x ∈ u, w x) * (g y)^2 := by rw [hmean y hy]; ring
      _ = ∑ x ∈ u, w x * (g (π x))^2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  have hexp (x : ι) : w x * (f x - g (π x))^2 =
      w x * (f x)^2 + w x * (g (π x))^2 - 2*(w x * f x * g (π x)) := by ring
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
  ring

/-- Cauchy's inequality restricts the mass of the fine density on any event whose
coarse density is bounded by `M`. All quantities use the same weights. -/
theorem event_mass_bound (s b : Finset ι) (w f g : ι → ℝ) (M : ℝ) (hbs : b ⊆ s)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hg : ∀ x ∈ b, g x ≤ M) :
    (∑ x ∈ b, w x * f x) ≤ (∑ x ∈ b, w x) * M +
      Real.sqrt (∑ x ∈ b, w x) * Real.sqrt (∑ x ∈ s, w x * (f x - g x)^2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt b (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * (f x - g x))
  have h1 : (∑ x ∈ b, Real.sqrt (w x) * (Real.sqrt (w x) * (f x - g x))) =
      ∑ x ∈ b, w x * (f x - g x) :=
    Finset.sum_congr rfl fun x hx => by rw [← mul_assoc, Real.mul_self_sqrt (hw x (hbs hx))]
  have h2 : (∑ x ∈ b, (Real.sqrt (w x))^2) = ∑ x ∈ b, w x :=
    Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hw x (hbs hx))
  have h3 : (∑ x ∈ b, (Real.sqrt (w x) * (f x - g x))^2) = ∑ x ∈ b, w x * (f x - g x)^2 :=
    Finset.sum_congr rfl fun x hx => by rw [mul_pow, Real.sq_sqrt (hw x (hbs hx))]
  rw [h1, h2, h3] at hcs
  have hsub : (∑ x ∈ b, w x * (f x - g x)^2) ≤ ∑ x ∈ s, w x * (f x - g x)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hbs (fun x hx _ => mul_nonneg (hw x hx) (sq_nonneg _))
  have hcoarse : (∑ x ∈ b, w x * g x) ≤ (∑ x ∈ b, w x) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hg x hx) (hw x (hbs hx))
  have hsplit : (∑ x ∈ b, w x * f x) = (∑ x ∈ b, w x * g x) + ∑ x ∈ b, w x * (f x - g x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  exact add_le_add hcoarse (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub) (Real.sqrt_nonneg _)))

/-- On an event of reference mass `1/q`, the normalized fine mass is controlled by the
coarse supremum and the square root of the refinement energy increment. -/
theorem inverse_mass_refinement_bound (s b : Finset ι) (t : Finset κ) (π : ι → κ)
    (w f : ι → ℝ) (g : κ → ℝ) (M q : ℝ) (hq : 0 < q)
    (hbs : b ⊆ s) (hw : ∀ x ∈ s, 0 ≤ w x) (hg : ∀ x ∈ b, g (π x) ≤ M)
    (hbq : (∑ x ∈ b, w x) = q⁻¹) (hmap : ∀ x ∈ s, π x ∈ t)
    (hmean : ∀ y ∈ t, (∑ x ∈ s.filter (fun x => π x = y), w x * f x) =
      (∑ x ∈ s.filter (fun x => π x = y), w x) * g y) :
    Real.sqrt q * (∑ x ∈ b, w x * f x) ≤ M / Real.sqrt q +
      Real.sqrt ((∑ x ∈ s, w x * (f x)^2) - ∑ x ∈ s, w x * (g (π x))^2) := by
  have h := event_mass_bound s b w f (fun x => g (π x)) M hbs hw hg
  rw [refinement_identity s t π w f g hmap hmean, hbq, Real.sqrt_inv] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg q)
  rw [mul_add] at hh
  have hmain : Real.sqrt q * (q⁻¹ * M) = M / Real.sqrt q := by
    calc
      _ = (Real.sqrt q / q) * M := by ring
      _ = _ := by rw [Real.sqrt_div_self]; ring
  rw [hmain, ← mul_assoc (Real.sqrt q) (Real.sqrt q)⁻¹,
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hq)), one_mul] at hh
  exact hh

/-- The collision probability of a finite probability vector controls its support size. -/
theorem support_collision_bound (s : Finset ι) (p : ι → ℝ) (hs : (∑ x ∈ s, p x) = 1) :
    1 ≤ (s.card : ℝ) * ∑ x ∈ s, (p x)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) p
  simpa [hs] using h

end Erdos41.ResidueEnergy
