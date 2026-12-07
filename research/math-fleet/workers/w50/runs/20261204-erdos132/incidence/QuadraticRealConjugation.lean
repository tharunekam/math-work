import QuadraticPaletteField
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace Erdos132.QuadraticRealConjugation
open Erdos132.QuadraticPaletteField

/-- A foreign real number satisfying a monic quadratic admits a genuinely
different real embedding over its coefficient subfield. The domain is the
concrete field range of the quadratic algebra in the reals. -/
theorem embedding {K : Subfield ℝ} {x : ℝ} (outside : x∉K)
    (u v : K) (relation : x^2=(v:ℝ)+(u:ℝ)*x) :
    ∃(J : Subfield ℝ) (inc : K≤J) (hx : x∈J) (σ : J →+* ℝ),
      (∀t : K, σ ⟨(t:ℝ),inc t.property⟩=(t:ℝ)) ∧ σ ⟨x,hx⟩≠x := by
  classical
  let y := (u:ℝ)-x
  have second : y^2=(v:ℝ)+(u:ℝ)*y := by
    dsimp only [y]
    linear_combination relation
  have foreign : y∉K := by
    intro inside
    have h := K.sub_mem u.property inside
    have equ : (u:ℝ)-y=x := by dsimp [y]; ring
    exact outside (equ ▸ h)
  have distinct : y≠x := by
    intro h
    have eq : x=(u:ℝ)/2 := by dsimp only [y] at h; linarith only [h]
    exact outside (eq.symm ▸ K.div_mem u.property (K.natCast_mem 2))
  haveI : Fact (∀r : K,r^2≠v+u*r) := ⟨by
    intro r root
    have cast := congrArg (fun z : K => (z:ℝ)) root
    push_cast at cast
    have fact : ((r:ℝ)-x)*((r:ℝ)-y)=0 := by
      dsimp only [y]
      linear_combination cast-relation
    rcases mul_eq_zero.mp fact with one|two
    · exact outside ((sub_eq_zero.mp one) ▸ r.property)
    · exact foreign ((sub_eq_zero.mp two) ▸ r.property)⟩
  let E := QuadraticAlgebra K v u
  let F : E →ₐ[K] ℝ := QuadraticAlgebra.lift ⟨x,by
    change x*x=(v:ℝ)*1+(u:ℝ)*x
    linear_combination relation⟩
  let G : E →ₐ[K] ℝ := QuadraticAlgebra.lift ⟨y,by
    change y*y=(v:ℝ)*1+(u:ℝ)*y
    linear_combination second⟩
  let w : E := QuadraticAlgebra.omega
  have fw : F w=x := by
    change (0:K) • (1:ℝ)+(1:K) • x=x
    simp
  have gw : G w=y := by
    change (0:K) • (1:ℝ)+(1:K) • y=y
    simp
  let J := F.toRingHom.fieldRange
  let iso : E ≃+* J := F.toRingHom.rangeRestrictFieldEquiv
  let σ : J →+* ℝ := G.toRingHom.comp iso.symm.toRingHom
  have iso_val (z : E) : (iso z:ℝ)=F z := rfl
  have action (z : E) : σ (iso z)=G z := by
    change G (iso.symm (iso z))=G z
    rw [iso.symm_apply_apply]
  have inc : K≤J := by
    intro t ht
    let r : K := ⟨t,ht⟩
    exact RingHom.mem_fieldRange.mpr ⟨algebraMap K E r,F.commutes r⟩
  have hx : x∈J := RingHom.mem_fieldRange.mpr ⟨w,fw⟩
  refine ⟨J,inc,hx,σ,?_,?_⟩
  · intro t
    have eq : iso (algebraMap K E t)=(⟨(t:ℝ),inc t.property⟩:J) :=
      Subtype.ext ((iso_val _).trans (F.commutes t))
    rw [←eq,action]
    exact G.commutes t
  · have eq : iso w=(⟨x,hx⟩:J) := Subtype.ext ((iso_val _).trans fw)
    rw [←eq,action,gw]
    exact distinct

/-- Extract a monic equation from any nonzero quadratic relation on a foreign
real number. Its leading coefficient is necessarily nonzero. -/
theorem monic {K : Subfield ℝ} {x : ℝ} (outside : x∉K) (a b c : K)
    (nz : (a:ℝ)≠0 ∨ (b:ℝ)≠0 ∨ (c:ℝ)≠0)
    (row : (a:ℝ)*x^2+(b:ℝ)*x+(c:ℝ)=0) :
    ∃u v : K,x^2=(v:ℝ)+(u:ℝ)*x := by
  have an : (a:ℝ)≠0 := by
    intro az
    have bc := linear_of_not_mem outside b c (by simpa [az] using row)
    rcases nz with t|t|t
    · exact t az
    · exact t bc.1
    · exact t bc.2
  refine ⟨-b/a,-c/a,?_⟩
  push_cast
  field_simp [an]
  linear_combination row

end Erdos132.QuadraticRealConjugation
#print axioms Erdos132.QuadraticRealConjugation.embedding
#print axioms Erdos132.QuadraticRealConjugation.monic
