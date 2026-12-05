import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2

/-! The exact residual weights lemma below is by @PianothShaveck (upstream PR 40581). The canonical split and its seed floor are by @alanaut24. -/
namespace MathFleet.W99.NextEleven
open scoped BigOperators

theorem residual_weights {a c K : ℕ} {Q : Finset ℕ}
    (ha : 0 < a) (ho : Odd a)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (hK : 0 < K) (hKo : ¬ 2 ∣ K)
    (E : 2^c * (2^a+1) * (∏ p ∈ Q, (p+1)) = 2^a * K * (∏ p ∈ Q, p)) :
    (∑ p ∈ Q, (p+1).factorization 2) + c = a ∧
    1 + a.factorization 3 + (∑ p ∈ Q, (p+1).factorization 3) = K.factorization 3 := by
  have V : 0 < ∏ p ∈ Q, p := Finset.prod_pos (fun p hp => (hQ p hp).1.pos)
  have U : 0 < ∏ p ∈ Q, (p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have vf (r : ℕ) (hr : r.Prime) (hn : ∀ p ∈ Q, p ≠ r) :
      (∏ p ∈ Q, p).factorization r = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hQ p hp).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => hn p hp ((Nat.prime_dvd_prime_iff_eq hr (hQ p hp).1).mp hd).symm
  have calcWeight (r : ℕ) :
      ((2:ℕ)^c).factorization r + ((2:ℕ)^a+1).factorization r + (∑ p ∈ Q, (p+1).factorization r) =
      ((2:ℕ)^a).factorization r + K.factorization r + (∏ p ∈ Q, p).factorization r := by
    have eq := congrArg (fun x : ℕ => x.factorization r) E
    change (2^c * (2^a+1) * (∏ p ∈ Q, (p+1))).factorization r = (2^a * K * (∏ p ∈ Q, p)).factorization r at eq
    rw [Nat.factorization_mul (a := 2^c * (2^a+1)) (by positivity) U.ne',
        Nat.factorization_mul (a := 2^a * K) (by positivity) V.ne',
        Nat.factorization_mul (a := 2^c) (b := 2^a+1) (by positivity) (by positivity),
        Nat.factorization_mul (a := 2^a) (b := K) (by positivity) hK.ne'] at eq
    simpa only [Finsupp.add_apply, Nat.factorization_prod_apply (g := fun p : ℕ => p+1)
      (fun p _ => Nat.succ_ne_zero p)] using eq
  have e2 : ¬ 2 ∣ 2^a+1 := by
    have hd : 2 ∣ (2:ℕ)^a := dvd_pow_self 2 ha.ne'
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have e3 : ((2:ℕ)^a+1).factorization 3 = 1 + a.factorization 3 := by
    rw [Nat.factorization_def _ Nat.prime_three, Nat.factorization_def _ Nat.prime_three]
    simpa only [one_pow, show (2:ℕ)+1 = 3 by decide, padicValNat_self] using
      (padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1) (by decide) (by decide) (by decide) ho)
  have h2 := calcWeight 2
  have h3 := calcWeight 3
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd e2, Nat.factorization_eq_zero_of_not_dvd hKo,
    vf 2 Nat.prime_two (fun p hp => (hQ p hp).2.1)] at h2
  have z (i : ℕ) : ((2:ℕ)^i).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  rw [z, z, e3,
    vf 3 Nat.prime_three (fun p hp => (hQ p hp).2.2)] at h3
  exact ⟨by omega, by omega⟩

/-- Peel the next-prime prefix 5,7,11 in one cancellation. The remaining
prime factors satisfy the old 10395 balance, the exact two-unit ternary
ledger, and the full seed floor that the present target supplies. -/
theorem peeled_core {a : ℕ} {P : Finset ℕ} (hlarge : 2^80 < a)
    (hm : a%6=1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P,(p+1)) = 2^(a+1)*243*(∏ p ∈ P,p))
    (floor : ∀ p ∈ P, p ∣ 2^a+1 → 2^81 ≤ p)
    (hsmall : ({5,7,11} : Finset ℕ) ⊆ P) (h17 : 17 ∉ P) :
    ∃ R : Finset ℕ,
      (∀ q ∈ R, q.Prime ∧ q ∉ ({2,3,5,7,11,17,23,137,547} : Finset ℕ)) ∧
      (∑ q ∈ R,(q+1).factorization 2)+13 = a ∧
      (∑ q ∈ R,(q+1).factorization 3) = 2 ∧
      (2^a+1)*(∏ q ∈ R,(q+1)) =
        2^(∑ q ∈ R,(q+1).factorization 2)*10395*(∏ q ∈ R,q) ∧
      (∀ q ∈ R, q ∣ 2^a+1 → 2^81 ≤ q) ∧
      (¬ 5 ∣ 2^a+1) ∧ (¬ 7 ∣ 2^a+1) ∧ (¬ 11 ∣ 2^a+1) := by
  let D : Finset ℕ := {5,7,11}
  let R := P \ D
  have good {p} (hp : p ∈ R) := hP p (Finset.mem_sdiff.mp hp).1
  have hD1 : ∏ p ∈ D, (p+1) = 576 := by dsimp [D]; decide +kernel
  have hD2 : ∏ p ∈ D, p = 385 := by dsimp [D]; decide +kernel
  have hu : (∏ p ∈ P, (p+1)) = 576 * ∏ p ∈ R, (p+1) := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hsmall]
    change (∏ p ∈ R,(p+1)) * (∏ p ∈ D,(p+1)) = 576 * ∏ p ∈ R,(p+1)
    rw [hD1, Nat.mul_comm]
  have hv : (∏ p ∈ P, p) = 385 * ∏ p ∈ R, p := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hsmall]
    change (∏ p ∈ R,p) * (∏ p ∈ D,p) = 385 * ∏ p ∈ R,p
    rw [hD2, Nat.mul_comm]
  rw [hu,hv,pow_succ] at E
  have norm : 2^13*(2^a+1)*(∏ q ∈ R,(q+1)) =
      2^a*10395*(∏ q ∈ R,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<18)
    calc
      _ = (2^a+1)*256*(576*∏ q ∈ R,(q+1)) := by ring
      _ = _ := E
      _ = _ := by ring
  have hv0 : a.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
  have hco : (10395:ℕ).factorization 3 = 3 := by
    have hlo : 3 ≤ (10395:ℕ).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : (10395:ℕ) ≠ 0)).mp
        (by decide : (3:ℕ)^3 ∣ 10395)
    have hhi : ¬ 4 ≤ (10395:ℕ).factorization 3 := fun h =>
      (by decide : ¬ (3:ℕ)^4 ∣ 10395)
        ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide : (10395:ℕ) ≠ 0)).mpr h)
    omega
  obtain ⟨w2,w3⟩ := residual_weights (by omega : 0<a) (Nat.odd_iff.mpr (by omega))
    (Q := R) (K := 10395) (c := 13) (fun p hp => ⟨(good hp).1, by have := (good hp).2.1; omega,
                                  by have := (good hp).2.1; omega⟩)
    (by decide) (by decide) norm
  have reduced : (2^a+1)*(∏ q ∈ R,(q+1)) =
        2^(∑ q ∈ R,(q+1).factorization 2)*10395*(∏ q ∈ R,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ)^13)
    calc
      _ = 2^13*(2^a+1)*(∏ q ∈ R,(q+1)) := by ring
      _ = _ := norm
      _ = _ := by rw [←w2,pow_add]; ring
  refine ⟨R, ?_, w2, by omega, reduced, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have hqP := (Finset.mem_sdiff.mp hq).1
    have hnot := (Finset.mem_sdiff.mp hq).2
    have hh := (good hq).2.2
    refine ⟨(good hq).1, ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at hnot
    have hqgt := (good hq).2.1
    have hq17 : q ≠ 17 := fun e => h17 (e ▸ hqP)
    omega
  · exact fun q hq => floor q (Finset.mem_sdiff.mp hq).1
  · exact fun d => (by decide : ¬ 2^81 ≤ 5) (floor _ (hsmall (by decide)) d)
  · exact fun d => (by decide : ¬ 2^81 ≤ 7) (floor _ (hsmall (by decide)) d)
  · exact fun d => (by decide : ¬ 2^81 ≤ 11) (floor _ (hsmall (by decide)) d)

#print axioms peeled_core
end MathFleet.W99.NextEleven
