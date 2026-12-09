import WildKummerTower

open Polynomial

namespace BealCM

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem registered_quartic_parameter_irreducible (y : ℤ)
    (hc : y^4 % 25=11 ∨ y^4 % 25=21) :
    let K := ℚ_[5]
    let T := CyclotomicField 5 K
    Irreducible ((X : T[X])^5 - C (algebraMap K T (-12*(y:K)))) := by
  let K := ℚ_[5]
  let T := CyclotomicField 5 K
  haveI : FiniteDimensional K T := IsCyclotomicExtension.finiteDimensional ({5}:Set ℕ) K T
  have h4 : Module.finrank K T=4 := by
    rw [IsCyclotomicExtension.finrank T cyclotomic_five_irreducible]
    decide
  have hp : Nat.Prime 5 := by decide
  apply (X_pow_sub_C_irreducible_iff_of_prime hp).mpr
  exact no_fifth_root_in_quartic h4 _ ((X_pow_sub_C_irreducible_iff_of_prime hp).mp
    (registered_quintic_five_adic y hc))

/-- Over the base field, the roots generate both layers. Two roots give back zeta:
if beta^5=a and a is a unit, zeta = (zeta*beta)*beta^4/a. -/
theorem kummer_roots_generate_tower {K T : Type*} [Field K] [Field T] [Algebra K T]
    (a : K) (ha : a≠0) (ζ : T) (hζ : IsPrimitiveRoot ζ 5)
    (hgen : Algebra.adjoin K ({ζ}:Set T)=⊤)
    (hirr : Irreducible ((X:T[X])^5-C (algebraMap K T a))) :
    let P := (X:T[X])^5-C (algebraMap K T a)
    letI : Fact (Irreducible P) := ⟨hirr⟩
    IsSplittingField K (AdjoinRoot P) ((X:K[X])^5-C a) := by
  classical
  let P := (X:T[X])^5-C (algebraMap K T a)
  let L := AdjoinRoot P
  haveI : Fact (Irreducible P) := ⟨hirr⟩
  let β : L := AdjoinRoot.root P
  let γ : L := algebraMap T L ζ
  let F : K[X] := X^5-C a
  let S : Subalgebra K L := Algebra.adjoin K (F.rootSet L)
  have hb : β^5=algebraMap K L a := by
    simpa [β,P,IsScalarTower.algebraMap_apply K T L] using
        root_X_pow_sub_C_pow 5 (algebraMap K T a)
  have hg : IsPrimitiveRoot γ 5 := hζ.map_of_injective (algebraMap T L).injective
  have root_mem (x : L) (hx : x^5=algebraMap K L a) : x∈S := by
    apply Algebra.subset_adjoin
    apply (Polynomial.mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by decide : 0<5) a)).2
    simpa [F,hx]
  have hbmem := root_mem β hb
  have hgbmem := root_mem (γ*β) (by rw [mul_pow,hg.pow_eq_one,hb,one_mul])
  have hγmem : γ∈S := by
    have hmem := S.mul_mem (S.mul_mem hgbmem (S.pow_mem hbmem 4)) (S.algebraMap_mem a⁻¹)
    have he : (γ*β)*β^4*algebraMap K L a⁻¹=γ := by
      rw [show (γ*β)*β^4=γ*β^5 by ring,hb,mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,mul_one]
    rwa [he] at hmem
  have ht (t : T) : algebraMap T L t∈S := by
    let J := S.comap (IsScalarTower.toAlgHom K T L)
    have hj : Algebra.adjoin K ({ζ} : Set T)≤J := Algebra.adjoin_singleton_le hγmem
    rw [hgen] at hj
    exact hj (show t∈(⊤:Subalgebra K T) from trivial)
  constructor
  · simpa [F] using X_pow_sub_C_splits_of_isPrimitiveRoot hg hb
  · change S=⊤
    apply top_unique
    intro x _
    refine AdjoinRoot.induction_on x ?_
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial n t =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
      exact S.mul_mem (ht t) (S.pow_mem hbmem n)

/-- The Kummer splitting field of the registered 5-adic branch has absolute
Galois-group cardinality twenty and a cyclic order-five subgroup over Q₅(zeta₅). -/
theorem registered_local_splitting_group (y : ℤ) (hc : y^4 % 25=11 ∨ y^4 % 25=21) :
    let K := ℚ_[5]
    let T := CyclotomicField 5 K
    let a := (-12*(y:K))
    let P := (X:T[X])^5-C (algebraMap K T a)
    letI : Fact (Irreducible P) := ⟨registered_quartic_parameter_irreducible y hc⟩
    let L := AdjoinRoot P
    IsSplittingField K L ((X:K[X])^5-C a) ∧ Nat.card (L ≃ₐ[K] L)=20 ∧
      IsCyclic (L ≃ₐ[T] L) ∧ Nat.card (L ≃ₐ[T] L)=5 := by
  classical
  let K := ℚ_[5]
  let T := CyclotomicField 5 K
  let a : K := -12*(y:K)
  let P := (X:T[X])^5-C (algebraMap K T a)
  let L := AdjoinRoot P
  have hi : Irreducible P := registered_quartic_parameter_irreducible y hc
  haveI : Fact (Irreducible P) := ⟨hi⟩
  have hirr : Irreducible ((X:K[X])^5-C a) := registered_quintic_five_adic y hc
  have ha : a≠0 := by
    intro h
    exact (X_pow_sub_C_irreducible_iff_of_prime (by decide : Nat.Prime 5)).mp hirr 0 (by simp [h])
  let ζ := IsCyclotomicExtension.zeta 5 K T
  have hz := IsCyclotomicExtension.zeta_spec 5 K T
  have hgen : Algebra.adjoin K ({ζ}:Set T)=⊤ := IsCyclotomicExtension.adjoin_primitive_root_eq_top hz
  haveI hsplit : IsSplittingField K L ((X:K[X])^5-C a) := kummer_roots_generate_tower a ha ζ hz hgen hi
  haveI : IsGalois K L := IsGalois.of_separable_splitting_field hirr.separable
  haveI : FiniteDimensional K L := IsSplittingField.finiteDimensional L ((X:K[X])^5-C a)
  obtain ⟨_,_,h20,_,hcyc,h5⟩ := registered_wild_kummer_tower y hc
  exact ⟨hsplit,(IsGalois.card_aut_eq_finrank K L).trans h20,hcyc,h5⟩

#print axioms kummer_roots_generate_tower
#print axioms registered_local_splitting_group
end BealCM
