import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Erdos132.ThreePrimeTorsion
variable {R K C : Type*} [CommRing R] [Field K] [Field C]

private theorem geometric (z : C) (n : ℕ) :
    (∑ i∈range n,z^i)*(z-1)=z^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linear_combination ih

theorem prime_to_three_kernel (emb : R →+* C) (inj : Function.Injective emb)
    (red : R →+* K) (three : (3:K)=0) (n : ℕ) (primeTo : ¬3∣n)
    (x : R) (root : x^n=1) (one : red x=1) : x=1 := by
  letI : CharP K 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr three
  by_contra ne
  have em : emb x≠1 := fun h => ne (inj (h.trans emb.map_one.symm))
  have er : (emb x)^n=1 := by simpa only [map_pow,map_one] using congrArg emb root
  have prod := geometric (emb x) n
  rw [er,sub_self] at prod
  have zero := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr em)
  have iz : (∑ i∈range n,x^i)=0 := by
    apply inj
    simpa only [map_sum,map_pow,map_zero] using zero
  have reduced : (n:K)=0 := by simpa [one] using congrArg red iz
  exact primeTo ((CharP.cast_eq_zero_iff K 3 n).mp reduced)

theorem lift_order (emb : R →+* C) (inj : Function.Injective emb) (red : R →+* K)
    (three : (3:K)=0) {d : ℕ} (coprime : Nat.Coprime 3 d) :
    ∀ (n : ℕ), 0<n → ∀ x : R, x^n=1 → IsPrimitiveRoot (red x) d →
      ∃ a : ℕ,IsPrimitiveRoot ((emb x)^(3^a)) d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x root residue
    by_cases divides : 3∣n
    · obtain ⟨k,hk⟩ := divides
      have small : k<n := by omega
      have positive : 0<k := by omega
      have cubic : (x^3)^k=1 := by rw [←pow_mul,←hk,root]
      have rp : IsPrimitiveRoot (red (x^3)) d := by
        simpa only [map_pow] using residue.pow_of_coprime 3 coprime
      obtain ⟨a,lift⟩ := ih k small positive (x^3) cubic rp
      refine ⟨a+1,?_⟩
      simpa only [map_pow,←pow_mul,pow_succ'] using lift
    · have zero : (x^d)^n=1 := by rw [←pow_mul,Nat.mul_comm d n,pow_mul,root,one_pow]
      have residual : red (x^d)=1 := by rw [map_pow,residue.pow_eq_one]
      have cap := prime_to_three_kernel emb inj red three n divides (x^d) zero residual
      refine ⟨0,?_⟩
      simp only [pow_zero,pow_one]
      refine ⟨by simpa only [map_pow,map_one] using congrArg emb cap,?_⟩
      intro l one
      have div : x^l=1 := inj (by simpa only [map_pow,map_one] using one)
      exact residue.dvd_of_pow_eq_one l (by simpa only [map_pow,map_one] using congrArg red div)

theorem residue_eight (u : K) (three : (3:K)=0) (gold : u^2=u+1) : IsPrimitiveRoot u 8 := by
  have four : u^4 = -1 := by linear_combination (u^2+u+2)*gold+(u+1)*three
  have eight : u^8=1 := by linear_combination (u^4-1)*four
  have ne : u^4≠1 := by
    intro eq
    apply (one_ne_zero : (1:K)≠0)
    linear_combination three+eq-four
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) eight
  intro p hp dv
  have p2 : p=2 := by
    have lim := Nat.le_of_dvd (by decide : 0<8) dv
    interval_cases p <;> norm_num at hp dv ⊢
  subst p
  exact ne

private theorem coprime_three_power (k : ℕ) : Nat.Coprime (3^k) 4 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.coprime_mul_iff_left]; exact ⟨ih,by decide⟩

theorem separating_exponent {r t A : C} (a k : ℕ)
    (eight : IsPrimitiveRoot (A^(3^a)) 8)
    (r3 : r^(2*3^k)=1) (t3 : t^(2*3^k)=1) :
    ∃ e : ℕ, 210∣e ∧ Even e ∧ r^e=1 ∧ t^e=1 ∧ IsPrimitiveRoot (A^e) 4 := by
  let e := 3^a*2*(105*3^k)
  have four : IsPrimitiveRoot ((A^(3^a))^2) 4 := eight.pow_of_dvd (by decide : 2≠0) (by decide)
  have cop : Nat.Coprime (105*3^k) 4 := Nat.coprime_mul_iff_left.mpr ⟨by decide,coprime_three_power k⟩
  have kill (v : C) (h : v^(2*3^k)=1) : v^e=1 := by
    have ei : e=(2*3^k)*(105*3^a) := by dsimp [e]; ring
    rw [ei,pow_mul,h,one_pow]
  refine ⟨e,⟨3^a*3^k,by dsimp [e]; ring⟩,⟨3^a*(105*3^k),by dsimp [e]; ring⟩,
    kill r r3, kill t t3,?_⟩
  simpa only [e,pow_mul] using four.pow_of_coprime (105*3^k) cop

end Erdos132.ThreePrimeTorsion

#print axioms Erdos132.ThreePrimeTorsion.prime_to_three_kernel
#print axioms Erdos132.ThreePrimeTorsion.lift_order
#print axioms Erdos132.ThreePrimeTorsion.residue_eight
#print axioms Erdos132.ThreePrimeTorsion.separating_exponent
