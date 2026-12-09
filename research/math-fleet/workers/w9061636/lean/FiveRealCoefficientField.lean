import FiveRegisteredIntegralRoots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- The actual wild and tame coefficient actions fix the real
cyclotomic generator in the registered radical algebra. -/
theorem binary_real_generator_fixed {R : Type*} [CommRing R]
    (a i : R) (hi : i ^ 2 = -1) :
    let z := zetaB a
    binaryWild a (z + z ^ 4) = z + z ^ 4 ∧
    binaryTame a i hi (z + z ^ 4) = z + z ^ 4 := by
  have power : ((zetaB a) ^ 4) ^ 4 = zetaB a := by
    calc
      _ = ((zetaB a) ^ 5) ^ 3 * zetaB a := by ring
      _ = zetaB a := by rw [zetaB_fifth]; ring
  constructor
  · simp
  · simp only [map_add, map_pow, binaryTame_zeta, power]
    exact add_comm _ _

/-- The same fixed generator belongs to every actual field lift with
the prescribed radical-order restriction. -/
theorem lifted_real_generator_fixed {R F : Type*} [CommRing R] [Field F]
    (a i : R) (hi : i ^ 2 = -1) (f : BinaryRing a →+* F)
    (T Q : F ≃+* F)
    (wild : ∀ x, T (f x) = f (binaryWild a x))
    (tame : ∀ x, Q (f x) = f (binaryTame a i hi x)) :
    T (f (zetaB a + (zetaB a) ^ 4)) = f (zetaB a + (zetaB a) ^ 4) ∧
    Q (f (zetaB a + (zetaB a) ^ 4)) = f (zetaB a + (zetaB a) ^ 4) := by
  obtain ⟨t, q⟩ := binary_real_generator_fixed a i hi
  constructor
  · rw [wild, t]
  · rw [tame, q]

/-- A base-field automorphism fixing the real generator is an actual
automorphism over the intermediate field it generates. -/
def overFixedGenerator {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ρ : F ≃ₐ[K] F) (z : F) (fixed : ρ z = z) :
    F ≃ₐ[IntermediateField.adjoin K ({z} : Set F)] F where
  toRingEquiv := ρ.toRingEquiv
  commutes' := by
    have whole : ∀ x ∈ IntermediateField.adjoin K ({z} : Set F), ρ • x = x :=
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff K ρ).mpr (by
        intro x hx
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact fixed)
    intro x
    exact whole x.val x.property

#print axioms binary_real_generator_fixed
#print axioms lifted_real_generator_fixed
#print axioms overFixedGenerator
end
end BealCM.FiveFibre.IntegralTower
