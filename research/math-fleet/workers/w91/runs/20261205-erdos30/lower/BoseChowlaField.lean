/-
SPDX-License-Identifier: Apache-2.0

The elementary shifted-product argument and unit construction are adapted from
Tomas Ortega, TomasOrtega/Sidon, Sidon/Constructions/BoseChowla.lean
(blob c30c353d4ef1ab460692af539de5bd5849193343), under Apache License 2.0.
This port uses the Formal Conjectures `IsSidon` predicate. Its closed-period
lower bound and specialization to all prime powers use the W38 cyclic lift.
-/
import CyclicBoundary
import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace W38.BoseChowlaField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A value outside the base field distinguishes the linear and constant
coefficients in the difference of the two monic quadratic products. -/
theorem shifted_product_pairs (θ : E) (hθ : θ ∉ Set.range (algebraMap F E))
    (a b c d : F)
    (he : (θ + algebraMap F E a) * (θ + algebraMap F E b) =
      (θ + algebraMap F E c) * (θ + algebraMap F E d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let u := a + b - c - d
  let v := a * b - c * d
  have hcoeff : θ * algebraMap F E u + algebraMap F E v = 0 := by
    dsimp [u, v]
    simp only [map_sub, map_add, map_mul]
    linear_combination he
  have hu : u = 0 := by
    by_contra hne
    have hu' : algebraMap F E u ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hne
    apply hθ
    refine ⟨-v / u, ?_⟩
    symm
    rw [map_div₀, map_neg]
    apply (eq_div_iff hu').mpr
    linear_combination hcoeff
  have hv : v = 0 := by
    apply (algebraMap F E).injective
    simpa only [hu, map_zero, mul_zero, zero_add] using hcoeff
  have hsum : a + b = c + d := by
    dsimp [u] at hu
    linear_combination hu
  have hprod : a * b = c * d := sub_eq_zero.mp hv
  have hroot : (a-c)*(a-d) = 0 := by
    calc
      (a-c)*(a-d) = a^2 - a*(c+d) + c*d := by ring
      _ = a^2 - a*(a+b) + a*b := by rw [← hsum, ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hroot with h | h
  · have hac := sub_eq_zero.mp h
    exact Or.inl ⟨hac, add_left_cancel (hac ▸ hsum)⟩
  · have had := sub_eq_zero.mp h
    refine Or.inr ⟨had, ?_⟩
    rw [had, add_comm c d] at hsum
    exact add_left_cancel hsum

/-- Each base-field element gives a nonzero element of the extension. -/
def shifted (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) (x : F) : Additive Eˣ :=
  Additive.ofMul (Units.mk0 (θ + algebraMap F E x) (by
    intro he
    apply hθ
    refine ⟨-x, ?_⟩
    rw [map_neg]
    linear_combination -he))

theorem shifted_injective (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    Function.Injective (shifted θ hθ) := by
  intro x y he
  have h := congrArg (fun z : Additive Eˣ => ((Additive.toMul z : Eˣ) : E)) he
  change θ + algebraMap F E x = θ + algebraMap F E y at h
  exact (algebraMap F E).injective (add_left_cancel h)

theorem shifted_range_sidon (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    IsSidon (Set.range (shifted θ hθ)) := by
  intro x hx y hy z hz w hw he
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨d, rfl⟩ := hw
  have h := congrArg (fun v : Additive Eˣ => ((Additive.toMul v : Eˣ) : E)) he
  change (θ + algebraMap F E a) * (θ + algebraMap F E b) =
    (θ + algebraMap F E c) * (θ + algebraMap F E d) at h
  rcases shifted_product_pairs θ hθ a b c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Reusable field-side Bose–Chowla theorem with the upstream Sidon predicate. -/
theorem exists_unit_sidon [Fintype F] [Fintype E]
    (hlt : Fintype.card F < Fintype.card E) :
    ∃ S : Finset (Additive Eˣ), IsSidon (S : Set (Additive Eˣ)) ∧ S.card = Fintype.card F := by
  classical
  have hout : ∃ θ : E, θ ∉ Set.range (algebraMap F E) := by
    by_contra! h
    have hsurj : Function.Surjective (algebraMap F E) := h
    exact (not_le_of_gt hlt) (Fintype.card_le_of_surjective _ hsurj)
  obtain ⟨θ, hθ⟩ := hout
  let S := Finset.univ.image (shifted θ hθ)
  have hS : (S : Set (Additive Eˣ)) = Set.range (shifted θ hθ) := by
    ext x
    simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  refine ⟨S, ?_, ?_⟩
  · rw [hS]
    exact shifted_range_sidon θ hθ
  · exact (Finset.card_image_of_injective Finset.univ (shifted_injective θ hθ)).trans
      Finset.card_univ

/-- The quadratic unit group has the order and the Sidon marks needed for
both the closed-period lift and the translated-window construction. -/
theorem quadratic_ruler_data (F : Type*) [Field F] [Finite F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    Nat.card (Additive (FiniteField.Extension F p 2)ˣ) = (Nat.card F)^2 - 1 ∧
    ∃ S : Finset (Additive (FiniteField.Extension F p 2)ˣ),
      S.Nonempty ∧ IsSidon (S : Set (Additive (FiniteField.Extension F p 2)ˣ)) ∧
        S.card = Nat.card F := by
  classical
  let E := FiniteField.Extension F p 2
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  have hE : Nat.card E = (Nat.card F)^2 := FiniteField.natCard_extension F p 2
  have hone : 1 < Nat.card F := Finite.one_lt_card
  have hpos : 0 < Nat.card F := by omega
  have hlt : Fintype.card F < Fintype.card E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hE]
    simpa only [pow_two, Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hone hpos
  obtain ⟨S, hS, hcard⟩ := exists_unit_sidon (F := F) (E := E) hlt
  have hcard' : S.card = Nat.card F := hcard.trans Nat.card_eq_fintype_card.symm
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard']
    exact hpos
  have hG : Nat.card (Additive Eˣ) = Nat.card E - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_additive, Fintype.card_units,
      Nat.card_eq_fintype_card]
  exact ⟨hG.trans (congrArg (fun n : ℕ => n - 1) hE), S, hne, hS, hcard'⟩

/-- Over every finite field of size q, a quadratic extension and one repeated
endpoint representative give q+1 distinct integer Sidon marks in [1,q²]. -/
theorem field_card_square_lower (F : Type*) [Field F] [Finite F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    Nat.card F + 1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((Nat.card F)^2)) := by
  classical
  let : Fintype (FiniteField.Extension F p 2) := Fintype.ofFinite _
  obtain ⟨hG, S, hne, hS, hcard⟩ := quadratic_ruler_data F p
  have hpos : 0 < (Nat.card F)^2 := pow_pos Nat.card_pos _
  have h := W38.SingerBoundary.card_add_one_le_interval_of_cyclic_sidon S hne hS
  rw [hcard, hG, Nat.sub_add_cancel (by omega)] at h
  exact h

/-- For every positive power q=p^e of a prime, h(q²) ≥ q+1. -/
theorem primePower_square_lower (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) :
    p^e + 1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p^e)^2)) := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [GaloisField.card p e he] using
    field_card_square_lower (GaloisField p e) p

theorem prime_square_lower (p : ℕ) (hp : p.Prime) :
    p + 1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (p^2)) := by
  simpa only [pow_one] using primePower_square_lower p 1 hp (by decide)

end

end W38.BoseChowlaField
