import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Erdos132.FiniteRealDifferences

open Finset
open scoped Classical

/-- One rational linear functional separates any finite subset of a rational vector space.
It only needs to avoid the kernels indexed by the finitely many nonzero differences. -/
theorem separating {V : Type*} [AddCommGroup V] [Module ℚ V] (S : Finset V) :
    ∃ f : V →ₗ[ℚ] ℚ, Set.InjOn f (S : Set V) := by
  classical
  let v (p : ↥S.offDiag) := p.val.1 - p.val.2
  have nonzero (p : ↥S.offDiag) : v p ≠ 0 :=
    sub_ne_zero.mpr (Finset.mem_offDiag.mp p.property).2.2
  obtain ⟨f,hf⟩ : ∃ f : V →ₗ[ℚ] ℚ, ∀ p, f (v p) ≠ 0 :=
    Module.exists_dual_forall_apply_ne_zero v nonzero
  refine ⟨f,?_⟩
  intro x hx y hy equal
  by_contra different
  have h := hf ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,different⟩⟩
  exact h (by change f (x-y)=0; rw [map_sub,equal,sub_self])

/-- An injective integer model of a finite set of real numbers that preserves
all equalities between differences. No bounded-denominator assumption is needed. -/
theorem model (S : Finset ℝ) :
    ∃ label : ℝ → ℤ, Set.InjOn label (S:Set ℝ) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a-b=c-d →
        label a-label b=label c-label d := by
  classical
  obtain ⟨f,injective⟩ := separating S
  let Q := S.image (fun x => f x)
  let T := ∏ q ∈ Q, q.den
  have positive : 0 < T := Finset.prod_pos (fun q _ => q.den_pos)
  have pos : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr positive).ne'
  have lift (q : ℚ) (hq : q ∈ Q) : ∃ z : ℤ, (z : ℝ)=(T : ℝ)*(q : ℝ) := by
    obtain ⟨m,hm⟩ := (dvd_prod_of_mem Rat.den hq : q.den ∣ T)
    refine ⟨q.num*(m : ℤ),?_⟩
    change T=q.den*m at hm
    rw [Rat.cast_def,hm]
    push_cast
    have nz : (q.den : ℝ)≠0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    field_simp [nz] <;> ring
  let label (x : ℝ) : ℤ := if h : x ∈ S then
    (lift (f x) (mem_image_of_mem (fun w => f w) h)).choose else 0
  have spec (x : ℝ) (hx : x ∈ S) : (label x : ℝ)=(T : ℝ)*(f x : ℝ) := by
    simpa only [label,dif_pos hx] using
      (lift (f x) (mem_image_of_mem (fun w => f w) hx)).choose_spec
  refine ⟨label,?_,?_⟩
  · intro x hx y hy equal
    have h := (spec x hx).symm.trans ((congrArg (fun z : ℤ => (z : ℝ)) equal).trans (spec y hy))
    exact injective hx hy (by exact_mod_cast (mul_left_cancel₀ pos h))
  · intro a ha b hb c hc d hd equal
    have h : f a-f b=f c-f d := by simpa only [map_sub] using congrArg f equal
    have hreal : (f a:ℝ)-(f b:ℝ)=(f c:ℝ)-(f d:ℝ) := by exact_mod_cast h
    have target : (label a:ℝ)-(label b:ℝ)=(label c:ℝ)-(label d:ℝ) := by
      rw [spec a ha,spec b hb,spec c hc,spec d hd,← mul_sub,← mul_sub,hreal]
    exact_mod_cast target

/-- The same model preserves reflected differences and therefore squared
differences across every quartet of sites in the finite set. -/
theorem squared_model (S : Finset ℝ) :
    ∃ label : ℝ → ℤ, Set.InjOn label (S:Set ℝ) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, (a-b)^2=(c-d)^2 →
        (label a-label b)^2=(label c-label d)^2 := by
  obtain ⟨label,inj,preserve⟩ := model S
  refine ⟨label,inj,?_⟩
  intro a ha b hb c hc d hd equal
  have zero : ((a-b)-(c-d))*((a-b)+(c-d))=0 := by nlinarith only [equal]
  rcases mul_eq_zero.mp zero with same | opposite
  · exact congrArg (fun z : ℤ => z^2) (preserve a ha b hb c hc d hd (sub_eq_zero.mp same))
  · have h := preserve a ha b hb d hd c hc (by linarith only [opposite])
    rw [h]
    ring

end Erdos132.FiniteRealDifferences

#print axioms Erdos132.FiniteRealDifferences.separating
#print axioms Erdos132.FiniteRealDifferences.model
#print axioms Erdos132.FiniteRealDifferences.squared_model
