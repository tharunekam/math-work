import ThirtyStarSieve
import CyclotomicIntegralTransfer
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Polynomial
namespace Erdos132.ThirtyStarSieve

private theorem mod_power {K : Type*} [Field K] {z : K} (nz : z≠0) (root : z^30=1) (k : ℤ) :
    z ^ ((k%30).toNat) = z^k := by
  have coe : (((k%30).toNat : ℕ):ℤ)=k%30 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have cast : z^(30:ℤ)=1 := by exact_mod_cast root
  calc
    _ = z^(k%30) := by rw [← zpow_natCast,coe]
    _ = z^(k%30+30*(k/30)) := by rw [zpow_add₀ nz,zpow_mul,cast,one_zpow,mul_one]
    _ = _ := congrArg (fun a : ℤ => z^a) (Int.emod_add_mul_ediv k 30)

private theorem prime_root : IsPrimitiveRoot (23 : ZMod 151) 30 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro l pos lt
  interval_cases l <;> decide +kernel

/-- The six-term relation remains true at the chosen genuine primitive root
in F₁₅₁, hence passes the exact 1680-row table. -/
theorem pass_of_powers {K : Type*} [Field K] [CharZero K] {z : K} (root : IsPrimitiveRoot z 30)
    (b q : ℤ) (s : ℕ)
    (eq : 1+z^((s:ℤ)-b)+z^((s:ℤ)-q)=z^b+z^q+z^(s:ℤ)) : check b q s=true := by
  let mon (j : ℤ) : ℤ[X] := X ^ ((j%30).toNat)
  let P := 1+mon ((s:ℤ)-b)+mon ((s:ℤ)-q) - (mon b+mon q+mon s)
  have nz : z≠0 := root.ne_zero (by decide)
  have val (k) : aeval z (mon k) = z^k := by
    simp only [mon,map_pow,aeval_X]
    exact mod_power nz root.pow_eq_one k
  have zero : aeval z P=0 := by simp only [P,map_sub,map_add,map_one,val,eq,sub_self]
  letI : Fact (Nat.Prime 151) := ⟨by decide⟩
  have field := CyclotomicIntegralTransfer.transfer (by decide) root prime_root P zero
  have specialize (k : ℤ) : aeval (23:ZMod 151) (mon k)=(ray k : ZMod 151) := by
    simp [mon,ray]
  simp only [P,map_sub,map_add,map_one,specialize,sub_eq_zero] at field
  have cast : ((1+ray ((s:ℤ)-b)+ray ((s:ℤ)-q) : ℕ) : ZMod 151) =
      ((ray b+ray q+ray s : ℕ) : ZMod 151) := by simpa using field
  simpa only [check,beq_iff_eq,ZMod.val_natCast] using congrArg ZMod.val cast

theorem actual_eight {K : Type*} [Field K] [CharZero K] {z : K} (root : IsPrimitiveRoot z 30)
    (b q : ℤ) (s : ℕ) (hb : b∈signed) (hq : q∈signed) (hs : s<30)
    (nonmirror : b+q≠0) (opposite : b*q<0)
    (eq : 1+z^((s:ℤ)-b)+z^((s:ℤ)-q)=z^b+z^q+z^(s:ℤ)) :
    (b,q,s)∈eight := by
  have pass := pass_of_powers root b q s eq
  have result : (b,q,s)∈census := by
    unfold census
    apply List.mem_flatMap.mpr
    refine ⟨b,hb,List.mem_flatMap.mpr ⟨q,hq,?_⟩⟩
    rw [if_neg nonmirror]
    exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨List.mem_range.mpr hs,pass⟩,rfl⟩
  rw [exact_twelve] at result
  rw [← exact_eight]
  exact List.mem_filter.mpr ⟨result,by simpa using opposite⟩

end Erdos132.ThirtyStarSieve

#print axioms Erdos132.ThirtyStarSieve.pass_of_powers
#print axioms Erdos132.ThirtyStarSieve.actual_eight
