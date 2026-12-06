import BlockIncrements
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Arbitrarily large increases in every sufficiently long block of new primes

Chinese remaindering bounds the number of admissible positions in one period Q by
the totient of Q. The elementary totient divisor sum and divergence of the prime
reciprocal series make Q / φ(Q) arbitrarily large.
-/

open scoped BigOperators

namespace WheelAdmissible

/-- Every complete Q-period has at most φ(Q) positions of an admissible set. -/
theorem admissible_period {Q b : ℕ} {S : Finset ℕ} (pos : 0 < Q) (good : Admissible S)
    (inside : S ⊆ Finset.Ico b (b+Q)) : S.card ≤ Q.totient := by
  classical
  let r (p : ℕ) := if h : p.Prime then (good p h).choose else 0
  have miss {p : ℕ} (h : p.Prime) : r p < p ∧ ∀ n ∈ S, ¬ n ≡ r p [MOD p] := by
    simpa only [r,dif_pos h] using (good p h).choose_spec
  have nz : ∀ p ∈ Q.primeFactors, (fun p : ℕ => p) p ≠ 0 := fun p hp =>
    (Nat.mem_primeFactors.mp hp).1.ne_zero
  have pp : Set.Pairwise (Q.primeFactors : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ => p) :=
    fun p hp q hq ne => (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).2 ne
  let t := Nat.chineseRemainderOfFinset (fun p => p-r p) (fun p : ℕ => p) Q.primeFactors nz pp
  let f (n : ℕ) := (n+(t : ℕ))%Q
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ pos),?_⟩
    apply Nat.coprime_of_dvd'
    intro p hp pq pf
    have mem := Nat.mem_primeFactors.mpr ⟨hp,pq,pos.ne'⟩
    have reduced := (Nat.mod_modEq (n+(t : ℕ)) Q).of_dvd pq
    have zero := reduced.symm.trans (Nat.modEq_zero_iff_dvd.mpr pf)
    have sum : r p + (p-r p) = p := by have h := (miss hp).1; omega
    have cmp : r p + (t : ℕ) ≡ 0 [MOD p] := by
      have eq := (t.2 p mem).add_left (r p)
      rw [sum] at eq
      exact eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
    exact ((miss hp).2 n hn (Nat.ModEq.add_right_cancel' (t : ℕ) (zero.trans cmp.symm))).elim
  · intro i hi j hj same
    obtain ⟨il,iu⟩ := Finset.mem_Ico.mp (inside hi)
    obtain ⟨jl,ju⟩ := Finset.mem_Ico.mp (inside hj)
    have cong : i ≡ j [MOD Q] := Nat.ModEq.add_right_cancel' (t : ℕ) same
    exact Nat.le_antisymm (cong.le_of_lt_add (by omega)) (cong.symm.le_of_lt_add (by omega))

/-- Some modulus has totient smaller by more than any given factor. -/
theorem exists_sparse_period (B : ℕ) : ∃ Q : ℕ, B * Q.totient < Q := by
  classical
  by_contra! uniform
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := (B : ℝ)) (fun p => by positivity)
  intro F
  let Q : ℕ := ∏ p ∈ F, (p : ℕ)
  have pos : 0 < Q := Finset.prod_pos fun p _ => p.2.pos
  let f (p : Nat.Primes) := Q / (p : ℕ)
  have dv {p : Nat.Primes} (hp : p ∈ F) : (p : ℕ) ∣ Q := Finset.dvd_prod_of_mem _ hp
  have identity {p : Nat.Primes} (hp : p ∈ F) : f p * (p : ℕ) = Q :=
    Nat.div_mul_cancel (dv hp)
  have inj : (F : Set Nat.Primes).InjOn f := by
    intro p hp q hq he
    have i := identity hp
    have j := identity hq
    have fp : 0 < f p := by
      by_contra! h
      have zero : f p = 0 := by omega
      have forced : 0 = Q := by simpa only [zero,zero_mul] using i
      omega
    rw [← he] at j
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left fp (i.trans j.symm))
  have subset : F.image f ⊆ Q.divisors := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨⟨p, (identity hp).symm⟩,pos.ne'⟩
  have natSum : ∑ p ∈ F, f p ≤ B * Q := by
    calc
      ∑ p ∈ F, f p = ∑ d ∈ F.image f, d := (Finset.sum_image (f := fun d : ℕ => d) inj).symm
      _ ≤ ∑ d ∈ Q.divisors, d := Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
      _ ≤ ∑ d ∈ Q.divisors, B*d.totient := Finset.sum_le_sum fun d _ => uniform d
      _ = B * Q := by rw [← Finset.mul_sum,Nat.sum_totient]
  have scaled : (∑ p ∈ F, (1 / (p : ℝ))) * (Q : ℝ) = (∑ p ∈ F, f p : ℕ) := by
    rw [Finset.sum_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have eq : (f p : ℝ) * (p : ℝ) = (Q : ℝ) := by exact_mod_cast identity hp
    have nzp : (p : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    rw [← eq]
    field_simp <;> ring
  have bound : (∑ p ∈ F, (1 / (p : ℝ))) * (Q : ℝ) ≤ (B : ℝ) * (Q : ℝ) := by
    rw [scaled]
    exact_mod_cast natSum
  exact (mul_le_mul_iff_left₀ (show (0 : ℝ) < Q by exact_mod_cast pos)).mp bound

/-- The infimum defining H(k) is a minimum. Multiples of the primorial give a witness. -/
theorem minDiameter_attained (k : ℕ) :
    ∃ b : ℕ, ∃ S : Finset ℕ, S.card = k ∧ Admissible S ∧
      S ⊆ Finset.Icc b (b + minDiameter k) := by
  classical
  let Q := primorial k
  have qpos : 0 < Q := primorial_pos k
  let f (i : ℕ) := (i+1)*Q
  have inj : Function.Injective f := by
    intro i j eq
    have e : i+1=j+1 := Nat.eq_of_mul_eq_mul_right qpos eq
    omega
  let S := (Finset.range k).image f
  have card : S.card=k := by
    simp only [S,Finset.card_image_of_injective _ inj,Finset.card_range]
  have hs : S ⊆ residual (fun _ => 1) k 0 (k*Q) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have small := Finset.mem_range.mp hi
    refine mem_residual.mpr ⟨Nat.mul_pos (Nat.succ_pos i) qpos, ?_, ?_⟩
    · simpa only [Nat.zero_add] using Nat.mul_le_mul_right Q (show i+1 ≤ k by omega)
    · rintro ⟨p,px,hp,hit⟩
      have pQ : p ∣ Q := hp.dvd_primorial_iff.mpr px
      have zero : f i ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right pQ _)
      exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hit.symm.trans zero))
  have adm := admissible_of_residual hs (show S.card ≤ k by omega)
  have ins : S ⊆ Finset.Icc 0 (0+k*Q) := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(mem_residual.mp (hs hn)).2.1⟩
  exact Nat.sInf_mem (s := {d : ℕ | ∃ b : ℕ, ∃ T : Finset ℕ, T.card=k ∧ Admissible T ∧
    T ⊆ Finset.Icc b (b+d)}) ⟨k*Q,0,S,card,adm,ins⟩

/-- An admissible tuple of φ(Q)+1 entries occupies a span of at least Q. -/
theorem diameter_totient (Q : ℕ) (pos : 0 < Q) : Q ≤ minDiameter (Q.totient+1) := by
  obtain ⟨b,S,card,good,inside⟩ := minDiameter_attained (Q.totient+1)
  by_contra! short
  have incl : S ⊆ Finset.Ico b (b+Q) := by
    intro n hn
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (inside hn)
    exact Finset.mem_Ico.mpr ⟨lo,by omega⟩
  have bad := admissible_period pos good incl
  omega

/-- A block with φ(Q) available fresh primes extends any optimizer by one complete Q-period. -/
theorem period_gain {x z Q : ℕ} {P : Finset ℕ} (xz : x ≤ z) (pos : 0 < Q)
    (old : Q.totient+1 ≤ x) (count : P.card = Q.totient)
    (fresh : ∀ p ∈ P, x < p ∧ p ≤ z ∧ p.Prime) :
    Erdos687.Y x + Q ≤ Erdos687.Y z := by
  have total := canonical_increment xz (show P.card+1 ≤ x by omega) fresh
  rw [count] at total
  exact (Nat.add_le_add_left (diameter_totient Q pos) _).trans total

/-- For every jump threshold, choose a length working for all sufficiently late blocks. -/
theorem syndetic_large_jumps (B : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ (p : ℕ → ℕ), StrictMono p → (∀ i, (p i).Prime) →
      ∀ n, m+1 ≤ p n → ∃ i < m, Erdos687.Y (p (n+i)) + B < Erdos687.Y (p (n+i+1)) := by
  obtain ⟨Q,ratio⟩ := exists_sparse_period B
  have pos : 0 < Q := by omega
  refine ⟨Q.totient,Nat.totient_pos.mpr pos,?_⟩
  intro p inc prime n enough
  exact exists_large_increment p inc prime n Q.totient B enough (ratio.trans_le (diameter_totient Q pos))

#print axioms admissible_period
#print axioms exists_sparse_period
#print axioms minDiameter_attained
#print axioms diameter_totient
#print axioms period_gain
#print axioms syndetic_large_jumps

end WheelAdmissible
