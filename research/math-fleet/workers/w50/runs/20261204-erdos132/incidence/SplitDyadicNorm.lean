import BinaryValuationLevels
import StableDVRDiameter
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos132.SplitDyadicNorm
open Finset Erdos132.PlanarGram BinaryValuationLevels
open OMA.S_erdos_132 (rareDistances)

/-- Simultaneous flips of two binary digits are a single binary cut
inside the classes of their equality invariant. -/
theorem both_flip (a b c d : Bool) :
    (a ≠ c ∧ b ≠ d) ↔ ((a == b) = (c == d) ∧ a ≠ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Two exact binary levels jointly form disjoint complete bipartite
blocks; the two parent keys may belong to unrelated types. -/
theorem joint_block {P Q : Type*} (g : Plane → P) (h : Plane → Q)
    (a b : Plane → Bool) (x y : Plane) :
    (g x = g y ∧ a x ≠ a y) ∧ (h x = h y ∧ b x ≠ b y) ↔
      (g x, h x, a x == b x) = (g y, h y, a y == b y) ∧ a x ≠ a y := by
  simp only [Prod.mk.injEq]
  have H := both_flip (a x) (b x) (a y) (b y)
  tauto

/-- At a split dyadic place the norm valuation is the sum of the two
local valuations. An unambiguous realized sum gives a rare distance.
No assertion is made about an ambiguous sum. -/
theorem rare_of_unique_split_grade {P Q : Type*} (A : Finset Plane)
    (grade : ℝ → ℕ) (left right : Plane → Plane → ℕ)
    (u v : ℕ) (g : Plane → P) (h : Plane → Q) (a b : Plane → Bool)
    (sum_grade : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      grade (dist x y) = left x y + right x y)
    (unique_split : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      left x y + right x y = u + v → left x y = u ∧ right x y = v)
    (left_model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (left x y = u ↔ g x = g y ∧ a x ≠ a y))
    (right_model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (right x y = v ↔ h x = h y ∧ b x ≠ b y))
    (realized : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ grade (dist x y) = u + v) :
    ∃ d ∈ rareDistances A, grade d = u + v := by
  apply rare_binary_grade A grade (fun x => (g x, h x, a x == b x)) a (u+v) _ realized
  intro x hx y hy ne
  rw [sum_grade x hx y hy ne, ← joint_block g h a b x y,
    ← left_model x hx y hy ne, ← right_model x hx y hy ne]
  constructor
  · exact unique_split x hx y hy ne
  · rintro ⟨hl, hr⟩
    rw [hl, hr]

/-- If all realized sums are unambiguous, the entire grade coloring
admits binary codes, not only the unit grade. -/
theorem card_le_two_pow_rare_of_split {P Q : Type*} (A : Finset Plane)
    (grade : ℝ → ℕ) (left right : Plane → Plane → ℕ)
    (u v : ℕ → ℕ) (g : ℕ → Plane → P) (h : ℕ → Plane → Q)
    (a b : ℕ → Plane → Bool)
    (sum_model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k,
      (grade (dist x y) = k ↔ left x y = u k ∧ right x y = v k))
    (left_model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k,
      (left x y = u k ↔ g k x = g k y ∧ a k x ≠ a k y))
    (right_model : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ k,
      (right x y = v k ↔ h k x = h k y ∧ b k x ≠ b k y)) :
    A.card ≤ 2 ^ (rareDistances A).card := by
  apply Erdos132.DyadicRare.card_le_two_pow_rare_of_bipartite_blocks A grade
    (fun k x => (g k x, h k x, a k x == b k x)) a
  intro x hx y hy ne k
  rw [sum_model x hx y hy ne k, left_model x hx y hy ne k,
    right_model x hx y hy ne k, joint_block]

/-- The two first digits can simultaneously differ as soon as each
digit is nonconstant. The witnesses need not be the same pair. -/
theorem simultaneous_flip {X : Type*} (A : Finset X) (a b : X → Bool)
    (ha : ∃ x ∈ A, ∃ y ∈ A, a x ≠ a y)
    (hb : ∃ x ∈ A, ∃ y ∈ A, b x ≠ b y) :
    ∃ x ∈ A, ∃ y ∈ A, a x ≠ a y ∧ b x ≠ b y := by
  obtain ⟨x,hx,y,hy,hxy⟩ := ha
  by_cases h : b x = b y
  · obtain ⟨w,hw,z,hz,hwz⟩ := hb
    have aux : ∃ t ∈ A, b x ≠ b t := by
      by_cases ht : b x = b w
      · exact ⟨z,hz,fun e => hwz (ht.symm.trans e)⟩
      · exact ⟨w,hw,ht⟩
    obtain ⟨t,ht,htb⟩ := aux
    by_cases hta : a x = a t
    · exact ⟨y,hy,t,ht,fun e => hxy (hta.trans e.symm),
        fun e => htb (h.trans e)⟩
    · exact ⟨x,hx,t,ht,hta,htb⟩
  · exact ⟨x,hx,y,hy,hxy,h⟩

theorem residue_diff (x y : ZMod 2) :
    x - y ≠ 0 ↔ decide (x = 0) ≠ decide (y = 0) := by
  fin_cases x <;> fin_cases y <;> decide

/-- Actual residue homomorphisms at two exchanged split dyadic primes:
the residue of the distance norm is a product in F₂. -/
theorem rare_split_residue {R : Type*} [CommRing R] (A : Finset Plane)
    (rho rho' : R →+* ZMod 2) (z : Plane → R) (score : ℝ → R)
    (scores : ∀ x ∈ A, ∀ y ∈ A,
      rho (score (dist x y)) = (rho (z x) - rho (z y)) *
        (rho' (z x) - rho' (z y)))
    (realized : ∃ x ∈ A, ∃ y ∈ A, rho (z x) ≠ rho (z y) ∧
      rho' (z x) ≠ rho' (z y)) :
    ∃ d ∈ rareDistances A, rho (score d) ≠ 0 := by
  classical
  let a (x : Plane) := decide (rho (z x) = 0)
  let b (x : Plane) := decide (rho' (z x) = 0)
  let grade (d : ℝ) : ℕ := if rho (score d) ≠ 0 then 0 else 1
  have iff_grade (d : ℝ) : grade d = 0 ↔ rho (score d) ≠ 0 := by
    by_cases hd : rho (score d) = 0 <;> simp [grade, hd]
  have model (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      grade (dist x y) = 0 ↔ (a x == b x) = (a y == b y) ∧ a x ≠ a y := by
    rw [iff_grade, scores x hx y hy, ← both_flip]
    constructor
    · intro h
      have h₁ : rho (z x) - rho (z y) ≠ 0 := by
        intro e
        exact h (by rw [e,zero_mul])
      have h₂ : rho' (z x) - rho' (z y) ≠ 0 := by
        intro e
        exact h (by rw [e,mul_zero])
      exact ⟨(residue_diff _ _).mp h₁,(residue_diff _ _).mp h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact mul_ne_zero ((residue_diff _ _).mpr h₁) ((residue_diff _ _).mpr h₂)
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := realized
  have hne : x ≠ y := fun e => h₁ (congrArg (fun t => rho (z t)) e)
  have hgrade := (iff_grade (dist x y)).mpr (by
    rw [scores x hx y hy]
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
  obtain ⟨d,hd,he⟩ := rare_binary_grade A grade (fun t => a t == b t) a 0
    (fun x hx y hy _ => model x hx y hy) ⟨x,hx,y,hy,hne,hgrade⟩
  exact ⟨d,hd,(iff_grade d).mp he⟩

/-- The product model follows from conjugation exchanging the two
residue maps; this works directly in the integral coordinate ring. -/
theorem rare_split_conjugate {R : Type*} [CommRing R] (A : Finset Plane)
    (rho : R →+* ZMod 2) (sigma : R →+* R) (z : Plane → R)
    (score : ℝ → R)
    (scores : ∀ x ∈ A, ∀ y ∈ A,
      score (dist x y) = (z x - z y) * sigma (z x - z y))
    (realized : ∃ x ∈ A, ∃ y ∈ A, rho (z x) ≠ rho (z y) ∧
      rho (sigma (z x)) ≠ rho (sigma (z y))) :
    ∃ d ∈ rareDistances A, rho (score d) ≠ 0 := by
  apply rare_split_residue A rho (rho.comp sigma) z score _ realized
  intro x hx y hy
  simp only [scores x hx y hy, RingHom.comp_apply, map_mul, map_sub]

/-- Nonconstancy at both exchanged dyadic places suffices; one
does not need to supply a pair witnessing both variations. -/
theorem rare_split_conjugate_of_nonconstant {R : Type*} [CommRing R]
    (A : Finset Plane) (rho : R →+* ZMod 2) (sigma : R →+* R)
    (z : Plane → R) (score : ℝ → R)
    (scores : ∀ x ∈ A, ∀ y ∈ A,
      score (dist x y) = (z x - z y) * sigma (z x - z y))
    (ha : ∃ x ∈ A, ∃ y ∈ A, rho (z x) ≠ rho (z y))
    (hb : ∃ x ∈ A, ∃ y ∈ A, rho (sigma (z x)) ≠ rho (sigma (z y))) :
    ∃ d ∈ rareDistances A, rho (score d) ≠ 0 := by
  let a (x : Plane) := decide (rho (z x) = 0)
  let b (x : Plane) := decide (rho (sigma (z x)) = 0)
  have h₁ : ∃ x ∈ A, ∃ y ∈ A, a x ≠ a y := by
    obtain ⟨x,hx,y,hy,ne⟩ := ha
    exact ⟨x,hx,y,hy,(residue_diff _ _).mp (sub_ne_zero.mpr ne)⟩
  have h₂ : ∃ x ∈ A, ∃ y ∈ A, b x ≠ b y := by
    obtain ⟨x,hx,y,hy,ne⟩ := hb
    exact ⟨x,hx,y,hy,(residue_diff _ _).mp (sub_ne_zero.mpr ne)⟩
  obtain ⟨x,hx,y,hy,hxya,hxyb⟩ := simultaneous_flip A a b h₁ h₂
  apply rare_split_conjugate A rho sigma z score scores
  exact ⟨x,hx,y,hy,sub_ne_zero.mp ((residue_diff _ _).mpr hxya),
    sub_ne_zero.mp ((residue_diff _ _).mpr hxyb)⟩

/-- In the normalized split-dyadic case, a nonunit geometric diameter
forces two rare distances. This is the opposite necessary condition
from the maximal valuation obstruction at stable primes. -/
theorem two_rare_of_nonunit_diameter {R : Type*} [CommRing R]
    (A : Finset Plane) (rho : R →+* ZMod 2) (sigma : R →+* R)
    (z : Plane → R) (score : ℝ → R)
    (scores : ∀ x ∈ A, ∀ y ∈ A,
      score (dist x y) = (z x - z y) * sigma (z x - z y))
    (ha : ∃ x ∈ A, ∃ y ∈ A, rho (z x) ≠ rho (z y))
    (hb : ∃ x ∈ A, ∃ y ∈ A, rho (sigma (z x)) ≠ rho (sigma (z y)))
    (D : ℝ) (hd : D ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (nonunit : rho (score D) = 0) : 2 ≤ (rareDistances A).card := by
  classical
  obtain ⟨d,hr,hu⟩ := rare_split_conjugate_of_nonconstant A rho sigma z score scores ha hb
  have diff : d ≠ D := by
    intro e
    rw [e] at hu
    exact hu nonunit
  have hD := Erdos132.StableDVRDiameter.diameter_rare A D hd upper
  have hcard : 1 < (rareDistances A).card :=
    Finset.one_lt_card.mpr ⟨d,hr,D,hD,diff⟩
  omega

end Erdos132.SplitDyadicNorm

#print axioms Erdos132.SplitDyadicNorm.both_flip
#print axioms Erdos132.SplitDyadicNorm.joint_block
#print axioms Erdos132.SplitDyadicNorm.rare_of_unique_split_grade
#print axioms Erdos132.SplitDyadicNorm.card_le_two_pow_rare_of_split
#print axioms Erdos132.SplitDyadicNorm.simultaneous_flip
#print axioms Erdos132.SplitDyadicNorm.residue_diff
#print axioms Erdos132.SplitDyadicNorm.rare_split_residue
#print axioms Erdos132.SplitDyadicNorm.rare_split_conjugate
#print axioms Erdos132.SplitDyadicNorm.rare_split_conjugate_of_nonconstant
#print axioms Erdos132.SplitDyadicNorm.two_rare_of_nonunit_diameter
