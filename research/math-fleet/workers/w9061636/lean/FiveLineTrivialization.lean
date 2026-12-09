import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Henselian

namespace BealCM.FiveFibre.FormalPicard

/-- A trivialization of an invertible module modulo a Henselian ideal
lifts to a trivialization of the module itself. Projectivity lifts the
linear functional, then a normalized preimage of one gives its inverse. -/
theorem lift_line_trivialization {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] (I : Ideal R) [HenselianRing R I] (g : M→ₗ[R](R⧸I))
    (sg : Function.Surjective g) :
    ∃e:M≃ₗ[R]R,∀v,Ideal.Quotient.mk I (e v)=g v := by
  let π : R→ₗ[R](R⧸I) := Algebra.linearMap R (R⧸I)
  have sπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨f,hf⟩ := Module.projective_lifting_property π g sπ
  obtain ⟨v,hv⟩ := sg 1
  have eq (x:M) : Ideal.Quotient.mk I (f x)=g x := DFunLike.congr_fun hf x
  haveI : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson (HenselianRing.jac (R:=R) (I:=I))
  have unit : IsUnit (f v) := (isUnit_map_iff _ _).mp (by rw [eq,hv]; exact isUnit_one)
  obtain ⟨u,hu⟩ := unit
  let w := (↑(u⁻¹):R) • v
  have fw : f w=1 := by simp [w,hu.symm]
  let ins : R→ₗ[R]M := (LinearMap.id : R→ₗ[R]R).smulRight w
  have left : Function.LeftInverse f ins := by
    intro a
    change f (a • w)=a
    rw [map_smul,fw,smul_eq_mul,mul_one]
  exact ⟨Module.Invertible.linearEquivOfLeftInverse left,fun x=>eq x⟩

#print axioms lift_line_trivialization
end BealCM.FiveFibre.FormalPicard
