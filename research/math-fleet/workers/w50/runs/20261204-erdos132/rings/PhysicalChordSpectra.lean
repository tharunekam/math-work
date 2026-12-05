import RegularRingCross
import RingSquaredSpectra

namespace Erdos132.PhysicalChordSpectra

open Finset
open Erdos132.TwoRingGeometry (spectrum crossSpectrum)
open Erdos132.RingSquaredSpectra (squares)
open Erdos132.RegularRingCross (Model)
open Erdos132.RegularRingCoordinates (rootValue site polygon)
open Erdos132.RingCrossCount (Pair direction)
open scoped Classical

attribute [local instance] Erdos132.RegularRingCoordinates.rootsFintype

noncomputable def crossRealParts (n m : ℕ) [NeZero n] [NeZero m] (t : ℂ) : Finset ℝ :=
  (univ : Finset (Pair n m)).image (fun p => (direction t p).re)

noncomputable def internalRealParts (n : ℕ) [NeZero n] : Finset ℝ :=
  ((univ : Finset (rootsOfUnity n ℂ)).erase 1).image (fun u => (rootValue u).re)

def cosineLaw (r s x : ℝ) : ℝ := r^2+s^2-2*r*s*x

theorem outer_radius (P : Model) : ‖P.outerScale‖ = ‖P.base‖*P.ratio := by
  simp [Model.outerScale,norm_mul,P.phase_unit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P.ratio_pos]

theorem cross_law (P : Model) {n m : ℕ} [NeZero n] [NeZero m] (q : Pair n m) :
    dist (site n P.center P.outerScale P.outer_ne q.1) (site m P.center P.base P.base_ne q.2)^2 =
      cosineLaw ‖P.outerScale‖ ‖P.base‖ (direction P.phase q).re := by
  rw [P.cross_square,Erdos132.RingPhase.chord_formula P.ratio _
    (Erdos132.RingCrossCount.unit_direction P.phase_unit q),outer_radius]
  unfold cosineLaw
  ring

private theorem unit_chord {n : ℕ} [NeZero n] (u : rootsOfUnity n ℂ) :
    ‖rootValue u-1‖^2 = 2-2*(rootValue u).re := by
  have h := Complex.normSq_eq_norm_sq (rootValue u)
  rw [Erdos132.RegularRingCoordinates.root_norm,Complex.normSq_apply] at h
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero]
  nlinarith only [h]

theorem internal_law {n : ℕ} [NeZero n] (c a : ℂ) (ha : a ≠ 0) (x y : rootsOfUnity n ℂ) :
    dist (site n c a ha x) (site n c a ha y)^2 = cosineLaw ‖a‖ ‖a‖ (rootValue (x/y)).re := by
  rw [Erdos132.RegularRingCoordinates.internal_distance,mul_pow,unit_chord]
  unfold cosineLaw
  ring

/-- Squaring the actual cross distances gives exactly the cosine-law image
of the attained real parts of the relative directions. -/
theorem physical_cross (P : Model) (n m : ℕ) [NeZero n] [NeZero m] :
    squares (crossSpectrum (P.outer n) (P.inner m)) =
      (crossRealParts n m P.phase).image (cosineLaw ‖P.outerScale‖ ‖P.base‖) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨d,hd,eq⟩ := mem_image.mp hz
    obtain ⟨⟨x,y⟩,both,len⟩ := mem_image.mp hd
    obtain ⟨xl,yl⟩ := mem_product.mp both
    obtain ⟨i,_,rfl⟩ := mem_map.mp xl
    obtain ⟨j,_,rfl⟩ := mem_map.mp yl
    let q : Pair n m := (i,j)
    exact mem_image.mpr ⟨(direction P.phase q).re,mem_image.mpr ⟨q,mem_univ _,rfl⟩,
      (cross_law P q).symm.trans ((congrArg (fun x : ℝ => x^2) len).trans eq)⟩
  · intro hz
    obtain ⟨v,hv,eq⟩ := mem_image.mp hz
    obtain ⟨q,_,rfl⟩ := mem_image.mp hv
    let x := site n P.center P.outerScale P.outer_ne q.1
    let y := site m P.center P.base P.base_ne q.2
    have known : dist x y ∈ crossSpectrum (P.outer n) (P.inner m) :=
      mem_image.mpr ⟨(x,y),mem_product.mpr
        ⟨mem_map.mpr ⟨q.1,mem_univ _,rfl⟩,mem_map.mpr ⟨q.2,mem_univ _,rfl⟩⟩,rfl⟩
    exact mem_image.mpr ⟨dist x y,known,(cross_law P q).trans eq⟩

/-- A squared internal distance has a nonidentity root quotient, and every
such quotient is physically realized by the pair (u,1). -/
theorem physical_internal (n : ℕ) [NeZero n] (c a : ℂ) (ha : a ≠ 0) :
    squares (spectrum (polygon n c a ha)) = (internalRealParts n).image (cosineLaw ‖a‖ ‖a‖) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨d,hd,eq⟩ := mem_image.mp hz
    obtain ⟨⟨x,y⟩,pair,len⟩ := mem_image.mp hd
    obtain ⟨xa,ya,ne⟩ := mem_offDiag.mp pair
    obtain ⟨i,_,rfl⟩ := mem_map.mp xa
    obtain ⟨j,_,rfl⟩ := mem_map.mp ya
    have ij : i ≠ j := fun h => ne (congrArg (site n c a ha) h)
    have neq : i/j ≠ 1 := fun h => ij (div_eq_one.mp h)
    exact mem_image.mpr ⟨(rootValue (i/j)).re,mem_image.mpr ⟨i/j,mem_erase.mpr ⟨neq,mem_univ _⟩,rfl⟩,
      (internal_law c a ha i j).symm.trans ((congrArg (fun x : ℝ => x^2) len).trans eq)⟩
  · intro hz
    obtain ⟨v,hv,eq⟩ := mem_image.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    let x := site n c a ha u
    let y := site n c a ha 1
    have ne : x ≠ y := (site n c a ha).injective.ne (mem_erase.mp hu).1
    have reached : dist x y ∈ spectrum (polygon n c a ha) := mem_image.mpr
      ⟨(x,y),mem_offDiag.mpr ⟨mem_map.mpr ⟨u,mem_univ _,rfl⟩,mem_map.mpr ⟨1,mem_univ _,rfl⟩,ne⟩,rfl⟩
    have formula : dist x y^2 = cosineLaw ‖a‖ ‖a‖ (rootValue u).re := by
      simpa only [div_one] using internal_law c a ha u 1
    exact mem_image.mpr ⟨dist x y,reached,formula.trans eq⟩

end Erdos132.PhysicalChordSpectra
#print axioms Erdos132.PhysicalChordSpectra.outer_radius
#print axioms Erdos132.PhysicalChordSpectra.cross_law
#print axioms Erdos132.PhysicalChordSpectra.internal_law
#print axioms Erdos132.PhysicalChordSpectra.physical_cross
#print axioms Erdos132.PhysicalChordSpectra.physical_internal
