import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Erdos132.CyclotomicPowerWitness

open Polynomial IsCyclotomicExtension

/-- An automorphism that raises every n-th root to its e-th power.
The field only needs to be the rational cyclotomic extension of order n. -/
theorem power_automorphism (F : Type*) [Field F] [Algebra ℚ F]
    {n e : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ F] (cop : e.Coprime n) :
    ∃ σ : F ≃ₐ[ℚ] F, ∀ x : F, x^n=1 → σ x=x^e := by
  let z := IsCyclotomicExtension.zeta n ℚ F
  have hz : IsPrimitiveRoot z n := IsCyclotomicExtension.zeta_spec n ℚ F
  have he : IsPrimitiveRoot (z^e) n := hz.pow_of_coprime e cop
  have irr : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat (NeZero.pos n)
  let σ : F ≃ₐ[ℚ] F := IsCyclotomicExtension.fromZetaAut he irr
  have spec : σ z = z^e := IsCyclotomicExtension.fromZetaAut_spec he irr
  refine ⟨σ,?_⟩
  intro x hx
  obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [←hk,map_pow,spec,←pow_mul,←pow_mul,Nat.mul_comm e k]

noncomputable abbrev circleField (z : ℂ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}

theorem generator_mem (z : ℂ) : z∈circleField z :=
  IntermediateField.subset_adjoin ℚ {z} (Set.mem_singleton z)

theorem root_mem {n : ℕ} [NeZero n] {z x : ℂ}
    (hz : IsPrimitiveRoot z n) (hx : x^n=1) : x∈circleField z := by
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [←hi]
  exact (circleField z).pow_mem (generator_mem z) i

theorem physical_power {n e : ℕ} [NeZero n] {z : ℂ}
    (hz : IsPrimitiveRoot z n) (cop : e.Coprime n) :
    ∃ σ : circleField z ≃ₐ[ℚ] circleField z,
      ∀ x : circleField z, x^n=1 → σ x=x^e := by
  letI : IsCyclotomicExtension {n} ℚ (circleField z) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
      (n:=n) (K:=ℚ) (L:=ℂ) (F:=circleField z) (hζ:=hz)).mpr rfl
  exact power_automorphism _ cop

theorem physical_double {n : ℕ} [NeZero n] {z : ℂ}
    (hz : IsPrimitiveRoot z n) (odd : Odd n) :
    ∃ σ : circleField z ≃ₐ[ℚ] circleField z,
      ∀ x : circleField z, x^n=1 → σ x=x^2 :=
  physical_power hz (Nat.coprime_two_left.mpr odd)

/-- Use the algebra structure from the splitting-field realization. -/
set_option backward.isDefEq.respectTransparency false in
local instance rationalCyclotomicInstance (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
  letI : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  exact CyclotomicField.isCyclotomicExtension n ℚ

/-- The same construction with an arbitrary choice of the physical generator:
the canonical abstract extension is embedded so that its zeta lands at z. -/
noncomputable def embed {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) :
    CyclotomicField n ℚ →ₐ[ℚ] ℂ :=
  let h := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  let E := h.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat (NeZero.pos n))
  E.symm ⟨z,(mem_primitiveRoots (NeZero.pos n)).mpr hz⟩

theorem embed_generator {n : ℕ} [NeZero n] {z : ℂ} (hz : IsPrimitiveRoot z n) :
    embed hz (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ))=z := by
  let h := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  let E := h.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat (NeZero.pos n))
  let u : primitiveRoots n ℂ := ⟨z,(mem_primitiveRoots (NeZero.pos n)).mpr hz⟩
  exact congrArg (fun v : primitiveRoots n ℂ => (v:ℂ)) (E.apply_symm_apply u)

theorem root_lift {n : ℕ} [NeZero n] {z x : ℂ}
    (hz : IsPrimitiveRoot z n) (hx : x^n=1) :
    ∃ w : CyclotomicField n ℚ, w^n=1 ∧ embed hz w=x := by
  obtain ⟨k,_,eq⟩ := hz.eq_pow_of_pow_eq_one hx
  refine ⟨IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)^k,?_,?_⟩
  · rw [←pow_mul,Nat.mul_comm k n,pow_mul,IsCyclotomicExtension.zeta_pow,one_pow]
  · rw [map_pow,embed_generator,eq]

theorem trace_doubling {F : Type*} [Field F] [Algebra ℚ F] {n : ℕ} [NeZero n]
    (σ : F ≃ₐ[ℚ] F) (action : ∀ x : F, x^n=1 → σ x=x^2) {x : F} (hx : x^n=1) :
    σ (x+x⁻¹)=(x+x⁻¹)^2-2 := by
  have xn : x≠0 := by
    intro zero
    rw [zero,zero_pow (NeZero.ne n)] at hx
    exact zero_ne_one hx
  rw [map_add,map_inv₀,action x hx]
  field_simp [xn]
  <;> ring

#print axioms power_automorphism
#print axioms physical_power
#print axioms physical_double
#print axioms embed_generator
#print axioms root_lift
#print axioms trace_doubling

end Erdos132.CyclotomicPowerWitness
