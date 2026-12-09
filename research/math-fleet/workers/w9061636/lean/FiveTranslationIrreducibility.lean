import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

namespace BealCM

/-- A wild order-five translation with zero orbit norm and an invertible
operator reversing it have no common eigenline in residual characteristic
different from 5. The conclusion works over every coefficient extension. -/
theorem five_translation_no_eigenline {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h₅ : (5:K)≠0) (T : V→ₗ[K] V) (Q : V≃ₗ[K] V)
    (hn : ∀ v, T (T (T (T v)))+T (T (T v))+T (T v)+T v+v=0)
    (hc : ∀ v, T (Q (T v))=Q v) {v : V} (hv : v≠0)
    (l m : K) (hT : T v=l • v) (hQ : Q v=m • v) : False := by
  have hm : m≠0 := by
    intro hm
    rw [hm,zero_smul] at hQ
    exact hv (Q.injective (hQ.trans Q.map_zero.symm))
  have hnorm : (l*(l*(l*l))+l*(l*l)+l*l+l+1) • v = 0 := by
    simpa [hT,map_smul,smul_smul,add_smul,mul_assoc] using hn v
  have hn' := (smul_eq_zero.mp hnorm).resolve_right hv
  have hvr : (l*m*l-m) • v=0 := by
    rw [sub_smul,sub_eq_zero]
    simpa [hT,hQ,map_smul,smul_smul,mul_assoc] using hc v
  have hr := (smul_eq_zero.mp hvr).resolve_right hv
  have hs : (l^2-1)*m=0 := by linear_combination hr
  have hs' := (mul_eq_zero.mp hs).resolve_right hm
  have hsplit : (l-1)*(l+1)=0 := by linear_combination hs'
  rcases mul_eq_zero.mp hsplit with plus | minus
  · rw [sub_eq_zero.mp plus] at hn'
    exact h₅ (by linear_combination hn')
  · have hl : l=(-1) := by linear_combination minus
    rw [hl] at hn'
    norm_num at hn'

/-- A line stable under all inertia would give simultaneous eigenvalues.
Thus the wild-five component can give global irreducibility using one
decomposition group, without ray-class character normalization. -/
theorem five_translation_no_stable_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h₅ : (5:K)≠0) (T : V→ₗ[K] V) (Q : V≃ₗ[K] V)
    (hn : ∀ v, T (T (T (T v)))+T (T (T v))+T (T v)+T v+v=0)
    (hc : ∀ v, T (Q (T v))=Q v) {v : V} (hv : v≠0)
    (hT : T v ∈ Submodule.span K {v}) (hQ : Q v ∈ Submodule.span K {v}) : False := by
  obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp hT
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp hQ
  exact five_translation_no_eigenline h₅ T Q hn hc hv l m hl.symm hm.symm

#print axioms five_translation_no_eigenline
#print axioms five_translation_no_stable_span
end BealCM
