import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import UnitaryExponentCoprime

/-! Separate odd primes supplied by cyclotomic factors of a unitary component.
The product identity and the value bound are the standard cyclotomic results in
Mathlib. No factorization of the individual cyclotomic values is required. -/
namespace UnitaryCyclotomicSuppliers

open scoped BigOperators
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf single_dvd odd_dvd)

def doubledIndices (t : ℕ) : Finset ℕ := (2*t).divisors \ t.divisors

def cyclotomicValue (x j : ℕ) : ℕ := ((cyclotomic j ℤ).eval (x : ℤ)).natAbs

private theorem abs_product {ι : Type*} (I : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ I, f i).natAbs = ∏ i ∈ I, (f i).natAbs := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [hi, Int.natAbs_mul, ih]

/-- The cyclotomic factors contributed by doubling the exponent multiply to the plus-one power. -/
theorem component_product {x t : ℕ} (hx : 1 < x) (ht : 0 < t) :
    (∏ j ∈ doubledIndices t, cyclotomicValue x j) = x^t+1 := by
  have dt : t ∣ 2*t := ⟨2, Nat.mul_comm 2 t⟩
  have poly := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ dt (by omega)
  have z := congrArg (Polynomial.eval (x : ℤ)) poly
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at z
  have big : (1 : ℤ) < (x : ℤ)^t := one_lt_pow₀ (by exact_mod_cast hx) ht.ne'
  have square : (x : ℤ)^(2*t) = ((x : ℤ)^t)^2 := by rw [Nat.mul_comm 2 t, pow_mul]
  rw [square] at z
  have fact : (∏ j ∈ doubledIndices t, (cyclotomic j ℤ).eval (x : ℤ)) = (x : ℤ)^t+1 := by
    apply mul_left_cancel₀ (show (x : ℤ)^t-1 ≠ 0 by omega)
    calc ((x : ℤ)^t-1) * (∏ j ∈ doubledIndices t, (cyclotomic j ℤ).eval (x : ℤ)) =
          ((x : ℤ)^t)^2-1 := z
         _ = _ := by ring
  calc (∏ j ∈ doubledIndices t, cyclotomicValue x j) = (∏ j ∈ doubledIndices t, (cyclotomic j ℤ).eval (x : ℤ)).natAbs :=
         (abs_product _ _).symm
       _ = ((x : ℤ)^t+1).natAbs := congrArg Int.natAbs fact
       _ = x^t+1 := by
         rw [show (x : ℤ)^t+1 = (↑(x^t+1 : ℕ) : ℤ) by push_cast <;> rfl] <;> rfl

private theorem large_value {x t j : ℕ} (hx : 3 ≤ x) (ht : 0 < t)
    (hj : j ∈ doubledIndices t) : 2 < cyclotomicValue x j := by
  obtain ⟨inDouble, outSingle⟩ := Finset.mem_sdiff.mp hj
  have jd := (Nat.mem_divisors.mp inDouble).1
  have jpos : 0 < j := Nat.pos_of_dvd_of_pos jd (by omega)
  have jne : j ≠ 1 := by
    rintro rfl
    exact outSingle (Nat.mem_divisors.mpr ⟨one_dvd _, ht.ne'⟩)
  have h := sub_one_lt_natAbs_cyclotomic_eval (n := j) (q := x) (by omega) (by omega)
  exact lt_of_le_of_lt (by omega : 2 ≤ x-1) h

private theorem factor_odd_prime {A M : ℕ} (big : 2 < A) (part : A ∣ M)
    (noFour : ¬4 ∣ M) : ∃ p, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ A := by
  by_cases even : 2 ∣ A
  · obtain ⟨v, rfl⟩ := even
    obtain ⟨p, hp, dv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    refine ⟨p, hp, ?_, dv.trans (show v ∣ 2*v from ⟨2, Nat.mul_comm 2 v⟩)⟩
    rintro rfl
    obtain ⟨w, rfl⟩ := dv
    exact noFour ((show 4 ∣ 2*(2*w) from ⟨w, by ring⟩).trans part)
  · obtain ⟨p, hp, dv⟩ := Nat.exists_prime_and_dvd (show A ≠ 1 by omega)
    exact ⟨p, hp, fun equality => even (equality ▸ dv), dv⟩

/-- Distinct large factors of an integer with a squarefree odd part and a single 2
have disjoint sets of odd prime divisors. In particular they admit a prime injection. -/
theorem distinct_odd_suppliers {ι : Type*} (I : Finset ι) (f : ι → ℕ) (M : ℕ)
    (big : ∀ i ∈ I, 2 < f i) (whole : (∏ i ∈ I, f i) = M) (noFour : ¬4 ∣ M)
    (simple : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p^2 ∣ M) :
    ∃ F : ↥I → ℕ, Function.Injective F ∧ ∀ i, (F i).Prime ∧ F i ≠ 2 ∧ F i ∣ f i := by
  classical
  have part (i : ↥I) : f i ∣ M := whole ▸ Finset.dvd_prod_of_mem f i.property
  have choices (i : ↥I) := factor_odd_prime (big i i.property) (part i) noFour
  choose F prime neTwo divides using choices
  refine ⟨F, ?_, fun i => ⟨prime i, neTwo i, divides i⟩⟩
  intro i j eq
  by_contra distinct
  have diff : i.val ≠ j.val := fun same => distinct (Subtype.ext same)
  have sub : ({i.val,j.val} : Finset ι) ⊆ I := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact i.property
    · exact j.property
  have pair : f i * f j ∣ M := by
    rw [← whole]
    simpa [diff] using Finset.prod_dvd_prod_of_subset _ _ f sub
  have fj : F i ∣ f j := eq.symm ▸ divides j
  have twice : F i ^ 2 ∣ f i * f j := by
    simpa only [sq] using mul_dvd_mul (divides i) fj
  exact simple _ (prime i) (neTwo i) (twice.trans pair)

/-- Every divisor of an odd exponent supplies a different odd prime of the plus-one power. -/
theorem divisor_suppliers {x t : ℕ} (hx : 3 ≤ x) (modFour : x % 4 = 1) (odd : Odd t)
    (simple : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p^2 ∣ x^t+1) :
    ∃ F : ↥t.divisors → ℕ, Function.Injective F ∧
      ∀ d, (F d).Prime ∧ F d ≠ 2 ∧ F d ∣ cyclotomicValue x (2*d) ∧ F d ∣ x^t+1 := by
  classical
  have ht : 0 < t := by obtain ⟨v,hv⟩ := odd; omega
  have nx : x ≡ 1 [MOD 4] := modFour
  have nt := nx.pow t
  simp only [one_pow] at nt
  change x^t % 4 = 1 at nt
  have prod := component_product (by omega : 1 < x) ht
  obtain ⟨G, inj, props⟩ := distinct_odd_suppliers (doubledIndices t) (cyclotomicValue x) (x^t+1)
      (fun i hi => large_value hx ht hi) prod (by omega) simple
  have entry (d : ↥t.divisors) : 2*(d : ℕ) ∈ doubledIndices t := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp d.property).1,
      by omega⟩, ?_⟩
    intro h
    have even : 2 ∣ t := (show 2 ∣ 2*(d : ℕ) from ⟨_,rfl⟩).trans (Nat.mem_divisors.mp h).1
    obtain ⟨v,hv⟩ := odd
    omega
  let lift (d : ↥t.divisors) : ↥(doubledIndices t) := ⟨2*(d : ℕ), entry d⟩
  refine ⟨fun d => G (lift d), ?_, ?_⟩
  · intro d e eq
    have eq' := congrArg Subtype.val (inj eq)
    change 2*(d : ℕ) = 2*(e : ℕ) at eq'
    exact Subtype.ext (by omega)
  · intro d
    obtain ⟨pr, p2, dv⟩ := props (lift d)
    have sub : cyclotomicValue x (2*d) ∣ x^t+1 := prod ▸ Finset.dvd_prod_of_mem _ (entry d)
    exact ⟨pr, p2, dv, dv.trans sub⟩

/-- In the unique-53 case, the divisor count of every odd exponent cofactor is
bounded by the binary exponent of the unitary-perfect number. -/
theorem divisor_count_le_binary {n a t : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (positive : 0 < a) (odd : Odd t) (level : n.factorization 53 = a*t) :
    t.divisors.card ≤ padicValNat 2 n := by
  classical
  let x : ℕ := 53^a
  have hx : 3 ≤ x := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    change 3 ≤ 53^(k+1)
    rw [pow_succ]
    have big : 0 < 53^k := by positivity
    omega
  have baseMod : 53 ≡ 1 [MOD 4] := by decide
  have modFour := baseMod.pow a
  simp only [one_pow] at modFour
  change x % 4 = 1 at modFour
  have power : x^t = 53^(n.factorization 53) := by
    change (53^a)^t = _
    rw [← pow_mul, ← level]
  have simple : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p^2 ∣ x^t+1 := by
    rw [power]
    exact UnitaryExponentCoprime.primary_component_squarefree hyp unique
  obtain ⟨F, injective, props⟩ := divisor_suppliers hx modFour odd simple
  let S := n.primeFactors.filter (fun p => p ≠ 2)
  have pp : Nat.Prime 53 := by decide
  have twice := ((unique 53).mpr rfl).2.2
  have bn := (dvd_pow_self 53 two_ne_zero).trans twice
  have member := mem_pf
    hyp.2.ne' pp bn
  have bmem : 53 ∈ S := Finset.mem_filter.mpr ⟨member, by decide⟩
  have supplier := single_dvd hyp member
  rw [Nat.add_comm 1] at supplier
  have pe := (pp.pow_dvd_iff_le_factorization hyp.2.ne').mp twice
  have source (d : ↥t.divisors) : F d ∈ S.erase 53 := by
    obtain ⟨prime, neTwo, _, dv⟩ := props d
    rw [power] at dv
    have pn := odd_dvd
      ((Nat.coprime_primes prime Nat.prime_two).mpr neTwo) (dv.trans supplier)
    apply Finset.mem_erase.mpr
    constructor
    · intro eq
      rw [eq] at dv
      have sub := Nat.dvd_sub dv (dvd_pow_self 53 (show n.factorization 53 ≠ 0 by omega))
      exact pp.not_dvd_one (by simpa using sub)
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, pn, hyp.2.ne'⟩, neTwo⟩
  let G : ↥t.divisors → ↥(S.erase 53) := fun d => ⟨F d, source d⟩
  have inj : Function.Injective G := fun _ _ eq => injective (congrArg Subtype.val eq)
  have capacity : t.divisors.card ≤ (S.erase 53).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective G inj
  rw [Finset.card_erase_of_mem bmem] at capacity
  have total : S.card ≤ padicValNat 2 n+1 := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hyp
  omega

end UnitaryCyclotomicSuppliers
