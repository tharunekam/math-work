import OriginalAxisCharacterCorrelation
import OriginalGraphWeight

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

private theorem weighted_fiber_character {X V : Type*} [Fintype X] [Fintype V] [AddCommGroup V]
    (O : Finset X) (L : X → V) (χ : AddChar V ℂ) :
    (∑ v : V, (((O.filter fun x => L x=v).card:ℂ)/(Fintype.card X:ℂ))*χ v) =
      𝔼 x : X, if x ∈ O then χ (L x) else 0 := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [div_mul_eq_mul_div]
  rw [←sum_div]
  apply congrArg (fun z : ℂ => z/(Fintype.card X:ℂ))
  have fiber (v : V) :
      ((O.filter fun x => L x=v).card:ℂ)*χ v=∑ x ∈ O, if L x=v then χ v else 0 := by
    rw [←sum_filter]
    simp
  simp_rw [fiber]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ O, χ (L x) := by
      apply sum_congr rfl
      intro x _
      simp
    _ = _ := by rw [←sum_filter]; simp

theorem original_mark_character_expect {G Z V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup Z] [Fintype V] [AddCommGroup V] {m : ℕ}
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V)
    (h : Fin m → G) (z : Z) (χ : AddChar V ℂ) :
    (∑ v : V, (originalMarkWeight A F h (z,v):ℂ)*χ v)=
      𝔼 x : Fin m → G, if ∀ S, (corner x h S,z) ∈ A then χ (mixed (fun w => F w z) x h) else 0 := by
  classical
  let O := OMA.OriginalRectangleMass.validOriginalOrigins A h z
  let L (x : Fin m → G) := OMA.MixedDifferenceFaces.mixed F x (x+h) z
  have mask (x : Fin m → G) : x ∈ O ↔ ∀ S, (corner x h S,z) ∈ A := by
    constructor
    · intro hx S
      have all := (mem_filter.mp hx).2
      rw [←masks_are_original_corners]
      exact all _
    · exact bool_mask_of_registration A x h z
  have lhs (v : V) : (originalMarkWeight A F h (z,v):ℂ) =
      ((O.filter fun x => L x=v).card:ℂ)/(Fintype.card (Fin m → G):ℂ) := by
    simp only [originalMarkWeight,O,L,Complex.ofReal_div,Complex.ofReal_natCast]
  simp_rw [lhs]
  rw [weighted_fiber_character]
  apply expect_congr rfl
  intro x _
  rw [mask,mixed_eq_original_faces]

private theorem mean_resample_axis {J G : Type*} [Fintype J] [DecidableEq J] [Fintype G] [AddCommGroup G]
    (f : (J → G) → ℂ) (i : J) : (𝔼 x : J → G, 𝔼 t : G, f (Function.update x i t))=𝔼 x : J → G, f x := by
  classical
  let single (t : G) := Function.update (0 : J → G) i t
  have eq (x : J → G) (t : G) : Function.update x i (t+x i)=x+single t := by
    funext j
    by_cases hj : j=i <;> simp [hj,single,Pi.add_apply,add_comm]
  have resample (x : J → G) : (𝔼 t : G, f (Function.update x i t))=
      𝔼 t : G, f (x+single t) := by
    simp_rw [←eq]
    exact (Fintype.expect_equiv (Equiv.addRight (x i)) _ _ (fun t => rfl)).symm
  have shift (t : G) : (𝔼 x : J → G, f (x+single t))=𝔼 x : J → G, f x :=
    Fintype.expect_equiv (Equiv.addRight (single t)) _ _ (fun x => rfl)
  simp_rw [resample]
  rw [expect_comm]
  simp only [shift,Fintype.expect_const]

/-- The transverse Fourier algebra bound is uniform in the original physical
height and the output character. It holds in each physical coordinate even
when the true surviving set has large output fibers. -/
theorem original_mark_character_transverse {G Z V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup Z] [Fintype V] [AddCommGroup V] {m : ℕ}
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V)
    (h : Fin m → G) (i : Fin m) (z : Z) (χ : AddChar V ℂ) :
    physicalFourierAlgebra (fun b => ∑ v : V,
      (originalMarkWeight A F (Function.update h i b) (z,v):ℂ)*χ v) ≤ 1 := by
  classical
  let P (x k : Fin m → G) : ℂ := if ∀ S, (corner x k S,z) ∈ A then χ (mixed (fun w => F w z) x k) else 0
  have replace (b : G) : (∑ v : V, (originalMarkWeight A F (Function.update h i b) (z,v):ℂ)*χ v)=
      𝔼 x : Fin m → G, 𝔼 t : G, P (Function.update x i t) (Function.update h i b) := by
    rw [original_mark_character_expect]
    exact (mean_resample_axis (fun x => P x (Function.update h i b)) i).symm
  simp_rw [replace]
  apply (original_fourier_algebra_expect _).trans
  simpa only [Fintype.expect_const] using (Finset.expect_le_expect (s := univ)
    (fun (x : Fin m → G) _ => original_axis_mark_is_correlation {w | (w,z) ∈ A} (fun w => F w z) χ x h i))

end E138Regularity.PhysicalProbeSampling
