import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

open Polynomial

namespace BealCM

/-- Restrict a polynomial on the reduced double-cover node to its two
coordinate axes. The first coordinate keeps X; the second keeps Y. -/
noncomputable def threeAxesRestriction (k : Type*) [Field k] :
    Polynomial (Polynomial k) →+* (Polynomial k × Polynomial k) :=
  (evalRingHom (0:Polynomial k)).prod (mapRingHom (evalRingHom (0:k)))

/-- The image consists exactly of pairs of functions whose values agree
at the intersection of the two elliptic branches. -/
theorem three_axes_functions_glue {k : Type*} [Field k] (f g : Polynomial k) :
    (f,g)∈(threeAxesRestriction k).range ↔ f.eval 0=g.eval 0 := by
  constructor
  · rintro ⟨p,hp⟩
    have hf : p.eval 0=f := congrArg Prod.fst hp
    have hg : p.map (evalRingHom (0:k))=g := congrArg Prod.snd hp
    rw [←hf,←hg,eval_zero_map]
    rfl
  · intro h
    let p : Polynomial (Polynomial k) := C f+g.map C-C (C (f.eval 0))
    refine ⟨p,Prod.ext ?_ ?_⟩
    · change p.eval 0=f
      simp [p,←h]
    · change p.map (evalRingHom (0:k))=g
      have hmap : (g.map (C : k →+* Polynomial k)).map (evalRingHom (0:k))=g := by
        ext i; simp
      simp [p,hmap]

/-- The sole relation when gluing the two axes is XY=0. The proof factors
Y from the vanishing horizontal restriction and X from every remaining
coefficient using the vanishing vertical restriction. -/
theorem three_axes_kernel (k : Type*) [Field k] :
    RingHom.ker (threeAxesRestriction k)=
      Ideal.span ({C (X:Polynomial k)*X} : Set (Polynomial (Polynomial k))) := by
  ext p
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro h
    have hy : p.eval 0=0 := congrArg Prod.fst h
    have hx : p.map (evalRingHom (0:k))=0 := congrArg Prod.snd h
    obtain ⟨g,hg⟩ : (X:Polynomial (Polynomial k))∣p :=
      X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
    have hgmap : g.map (evalRingHom (0:k))=0 := by
      rw [hg,Polynomial.map_mul,map_X] at hx
      exact (mul_eq_zero.mp hx).resolve_left X_ne_zero
    have hcx : C (X:Polynomial k)∣g := by
      apply (C_dvd_iff_dvd_coeff _ _).mpr
      intro j
      apply X_dvd_iff.mpr
      rw [coeff_zero_eq_eval_zero]
      have hcoeff := congrArg (fun v : Polynomial k => v.coeff j) hgmap
      simpa [coeff_map] using hcoeff
    obtain ⟨q,hq⟩ := hcx
    exact ⟨q,by rw [hg,hq]; ring⟩
  · rintro ⟨q,rfl⟩
    apply Prod.ext
    · change (((C (X:Polynomial k)*X)*q).eval 0)=0
      simp
    · change ((C (X:Polynomial k)*X)*q).map (evalRingHom (0:k))=0
      simp

/-- The actual two-branch nodal coordinate ring is the ring of compatible
functions on its normalisation, with compatibility described above. -/
noncomputable def threeNodeNormalisation (k : Type*) [Field k] :
    (Polynomial (Polynomial k) ⧸ Ideal.span ({C (X:Polynomial k)*X} :
      Set (Polynomial (Polynomial k)))) ≃+* (threeAxesRestriction k).range :=
  (Ideal.quotEquivOfEq (three_axes_kernel k).symm).trans (threeAxesRestriction k).quotientKerEquivRange

#print axioms three_axes_functions_glue
#print axioms three_axes_kernel
#print axioms threeNodeNormalisation
end BealCM
