import FreyBranchAlgebra
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Polynomial

namespace BealCM
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A root of the genuine Frey sextic generates the same quintic field as a
fifth root of -12Y. Its minimal polynomial is the Hensel quintic factor in
the 5-adic factorization. -/
theorem registered_matching_branch_field (k y : ℤ) (hc : y^4 % 25 = 11 ∨ y^4 % 25 = 21) :
    let P : Polynomial ℤ_[5] := X^5-C (-12*(y : ℤ_[5]))
    let L := AdjoinRoot (P.map (algebraMap ℤ_[5] ℚ_[5]))
    ∃ r : L, (aeval r) (branchSextic (k : ℚ_[5]) (-12*(y : ℚ_[5]))) = 0 ∧
      (minpoly ℚ_[5] r).natDegree = 5 ∧ Algebra.adjoin ℚ_[5] ({r} : Set L) = ⊤ := by
  let R := ℤ_[5]
  let K := ℚ_[5]
  let a : R := -12*(y:R)
  let P : R[X] := X^5-C a
  let A := AdjoinRoot P
  let i : R →+* K := algebraMap R K
  let PK := P.map i
  let L := AdjoinRoot PK
  have hPm : P.Monic := monic_X_pow_sub_C a (by decide : 5≠0)
  have hPir : Irreducible PK := by
    simpa [PK,P,i,a,R,K] using registered_quintic_five_adic y hc
  have hP : Irreducible P := (hPm.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := K)).mpr hPir
  haveI : IsDomain A := AdjoinRoot.isDomain_of_prime hP.prime
  haveI : Fact (Irreducible PK) := ⟨hPir⟩
  let φ : A →ₐ[R] L := AdjoinRoot.mapAlgHom (Algebra.ofId R K) P PK (dvd_refl _)
  obtain ⟨r,_,hF,_,hbase⟩ := registered_frey_root_in_quintic_algebra k y hc
  obtain ⟨r₀,Q,_,hQm,hQdeg,hfac,_,hQir⟩ := registered_frey_five_adic_factor k y hc
  have hf : (aeval r) (branchSextic (k : R) a) = 0 := by
    simpa [branchSextic, a] using hF
  have hz := hf
  rw [show branchSextic (k:R) a = (X-C r₀)*Q from hfac,map_mul,map_sub,aeval_X,aeval_C] at hz
  have hneq : r-algebraMap R A r₀ ≠0 := sub_ne_zero.mpr (Ne.symm (hbase r₀))
  have hQr : (aeval r) Q = 0 := (mul_eq_zero.mp hz).resolve_left hneq
  have transfer (T : R[X]) : (aeval (φ r)) (T.map i) = φ ((aeval r) T) := by
    rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R K L).symm T (φ r),aeval_algHom_apply]
  have hroot : (aeval (φ r)) (Q.map i)=0 := by rw [transfer,hQr,map_zero]
  have hnm : Q.map i = minpoly K (φ r) :=
    minpoly.eq_of_irreducible_of_monic hQir hroot (hQm.map i)
  have hdeg : (minpoly K (φ r)).natDegree=5 := by
    rw [←hnm,hQm.natDegree_map i,hQdeg]
  have hInt : IsIntegral K (φ r) := ⟨Q.map i,hQm.map i,hroot⟩
  have hPkdeg : PK.natDegree = 5 := by
    change (P.map i).natDegree = 5
    rw [hPm.natDegree_map]; exact natDegree_X_pow_sub_C
  let BP := AdjoinRoot.powerBasis' (hPm.map i)
  haveI : Module.Finite K L := (hPm.map i).finite_adjoinRoot
  have htoprank : Module.finrank K (⊤ : Subalgebra K L) = 5 := by
    rw [(Subalgebra.topEquiv (R := K) (A := L)).toLinearEquiv.finrank_eq,BP.finrank]
    exact hPkdeg
  refine ⟨φ r,?_,hdeg,?_⟩
  · have hh : (aeval (φ r)) ((branchSextic (k:R) a).map i)=0 := by rw [transfer,hf,map_zero]
    simpa [branchSextic,a,i,K,R] using hh
  · apply Subalgebra.eq_of_le_of_finrank_eq le_top
    rw [(Algebra.adjoin.powerBasis hInt).finrank,Algebra.adjoin.powerBasis_dim,hdeg,htoprank]

#print axioms registered_matching_branch_field
end BealCM
