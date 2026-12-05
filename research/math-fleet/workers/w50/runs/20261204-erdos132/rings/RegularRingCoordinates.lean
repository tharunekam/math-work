import TwoRingGeometry
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erdos132.RegularRingCoordinates

open Finset
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.CircleIncidence (Plane)
open scoped Classical

noncomputable def rootsFintype (n : ℕ) [NeZero n] : Fintype (rootsOfUnity n ℂ) :=
  Fintype.ofFinite _

attribute [local instance] rootsFintype

noncomputable def chart : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

def rootValue {n : ℕ} (x : rootsOfUnity n ℂ) : ℂ := ((x : ℂˣ) : ℂ)

theorem root_norm {n : ℕ} [NeZero n] (x : rootsOfUnity n ℂ) : ‖rootValue x‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity x.property

theorem root_ne_zero {n : ℕ} (x : rootsOfUnity n ℂ) : rootValue x ≠ 0 := (x.val : ℂˣ).ne_zero

theorem root_div {n : ℕ} (x y : rootsOfUnity n ℂ) : rootValue (x/y) = rootValue x / rootValue y := by
  simp [rootValue]

/-- Translation and multiplication by a nonzero complex scale give every
position, positive radius and angular phase of a full regular polygon. -/
noncomputable def site (n : ℕ) (c a : ℂ) (ha : a ≠ 0) : rootsOfUnity n ℂ ↪ Plane where
  toFun x := chart (c+a*rootValue x)
  inj' := by
    intro x y eq
    exact Subtype.ext (Units.ext (mul_left_cancel₀ ha (add_left_cancel (chart.injective eq))))

noncomputable def polygon (n : ℕ) [NeZero n] (c a : ℂ) (ha : a ≠ 0) : Finset Plane :=
  univ.map (site n c a ha)

theorem polygon_card (n : ℕ) [NeZero n] (c a : ℂ) (ha : a ≠ 0) :
    (polygon n c a ha).card = n := by
  change (univ.map (site n c a ha)).card = n
  rw [card_map,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]

theorem polygon_circle (n : ℕ) [NeZero n] (c a : ℂ) (ha : a ≠ 0) :
    ∀ x ∈ polygon n c a ha, dist x (chart c) = ‖a‖ := by
  classical
  intro x hx
  obtain ⟨u,_,rfl⟩ := mem_map.mp hx
  change dist (chart (c+a*rootValue u)) (chart c) = ‖a‖
  rw [chart.dist_map,dist_eq_norm,add_sub_cancel_left,norm_mul,root_norm,mul_one]

theorem internal_distance {n : ℕ} [NeZero n] (c a : ℂ) (ha : a ≠ 0)
    (x y : rootsOfUnity n ℂ) :
    dist (site n c a ha x) (site n c a ha y) = ‖a‖*‖rootValue (x/y) - 1‖ := by
  change dist (chart (c+a*rootValue x)) (chart (c+a*rootValue y)) = _
  rw [chart.dist_map,dist_eq_norm,root_div]
  have factor : c+a*rootValue x - (c+a*rootValue y) =
      a*((rootValue x/rootValue y-1)*rootValue y) := by
    field_simp [root_ne_zero y] <;> ring
  rw [factor,norm_mul,norm_mul,root_norm,mul_one]

noncomputable def chord (a : ℂ) (u : ℂˣ) : ℝ := ‖a‖*‖(u:ℂ)-1‖

/-- Chords indexed by inverse angular quotients have the same physical length. -/
theorem chord_inverse (a : ℂ) {u : ℂˣ} (unit : ‖(u:ℂ)‖ = 1) :
    chord a u⁻¹ = chord a u := by
  have fac : ((u:ℂ)⁻¹-1)*(u:ℂ) = 1-(u:ℂ) := by field_simp [u.ne_zero] <;> ring
  have h := congrArg norm fac
  rw [norm_mul,unit,mul_one,norm_sub_rev (1:ℂ) (u:ℂ)] at h
  change ‖a‖*‖((u⁻¹ : ℂˣ) : ℂ)-1‖ = ‖a‖*‖(u:ℂ)-1‖
  simpa only [Units.val_inv_eq_inv_val,h]

/-- Every internal nonzero chord is indexed by a nonidentity root. -/
theorem internal_spectrum_subset (n : ℕ) [NeZero n] (c a : ℂ) (ha : a ≠ 0) :
    spectrum (polygon n c a ha) ⊆
      ((univ : Finset (rootsOfUnity n ℂ)).erase 1).image (fun u : rootsOfUnity n ℂ => chord a (u : ℂˣ)) := by
  classical
  intro d hd
  obtain ⟨⟨x,y⟩,off,len⟩ := mem_image.mp hd
  obtain ⟨xp,yp,ne⟩ := mem_offDiag.mp off
  obtain ⟨i,_,rfl⟩ := mem_map.mp xp
  obtain ⟨j,_,rfl⟩ := mem_map.mp yp
  have ij : i ≠ j := fun eq => ne (congrArg (site n c a ha) eq)
  have distinct : i/j ≠ 1 := fun eq => ij (div_eq_one.mp eq)
  apply mem_image.mpr
  refine ⟨i/j,mem_erase.mpr ⟨distinct,mem_univ _⟩,?_⟩
  exact (internal_distance c a ha i j).symm.trans len

theorem internal_spectrum_card (n : ℕ) [NeZero n] (c a : ℂ) (ha : a ≠ 0) :
    (spectrum (polygon n c a ha)).card ≤ n := by
  classical
  have sub := card_le_card (internal_spectrum_subset n c a ha)
  have erase := card_le_card (erase_subset (1 : rootsOfUnity n ℂ) univ)
  have all : (univ : Finset (rootsOfUnity n ℂ)).card = n := by
    rw [card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  exact sub.trans (card_image_le.trans (erase.trans all.le))

end Erdos132.RegularRingCoordinates
#print axioms Erdos132.RegularRingCoordinates.polygon_card
#print axioms Erdos132.RegularRingCoordinates.polygon_circle
#print axioms Erdos132.RegularRingCoordinates.internal_distance
#print axioms Erdos132.RegularRingCoordinates.chord_inverse
#print axioms Erdos132.RegularRingCoordinates.internal_spectrum_subset
#print axioms Erdos132.RegularRingCoordinates.internal_spectrum_card
