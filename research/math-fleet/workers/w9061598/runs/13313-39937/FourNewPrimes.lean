import FermatObstruction
import BinaryFermat
import PrimePowers

namespace E1052Simultaneous

private theorem two_in_layer {a : Nat} (ha : 1 < a) (odd : a % 2 = 1)
    (hg : Nat.gcd a ((2 ^ (a-1) % a)-1) = 1) :
    ∃ p q : Nat, IsPrimeDivisor p ∧ IsPrimeDivisor q ∧ p ∣ a ∧ q ∣ a ∧ p ≠ q := by
  apply two_primes_of_not_power ha
  intro p hp k eq
  have hp0 := hp.1
  by_cases he : p = 2
  · subst p
    cases k with
    | zero => rw [Nat.pow_zero] at eq; omega
    | succ t =>
      rw [eq, Nat.pow_succ, Nat.mul_mod_left] at odd
      contradiction
  · have gt : 2 < p := by omega
    exact not_power_of_fermat ha gt (fermat_two hp gt) hg eq

theorem four_new_primes {n : Nat}
    (hfirst : 13313 ^ 64 + 1 ∣ 2*n) (hsecond : 39937 ^ 64 + 1 ∣ 2*n) :
    ∃ p q r s : Nat,
      (p ∣ firstCofactor ∧ q ∣ firstCofactor ∧ r ∣ secondCofactor ∧ s ∣ secondCofactor) ∧
      [p,q,r,s].Nodup ∧ ∀ x ∈ [p,q,r,s], IsPrimeDivisor x ∧ x ∣ n ∧ ¬ x ∣ earlierSeeds := by
  rw [← first_odd_layer] at hfirst
  rw [← second_odd_layer] at hsecond
  have hA : firstCofactor ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hfirst
  have hB : secondCofactor ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hsecond
  obtain ⟨p,q,hp,hq,hpa,hqa,hpq⟩ := two_in_layer (by decide +kernel : 1 < firstCofactor)
    (by decide +kernel) first_fermat_gcd
  obtain ⟨r,s,hr,hs,hrb,hsb,hrs⟩ := two_in_layer (by decide +kernel : 1 < secondCofactor)
    (by decide +kernel) second_fermat_gcd
  have separate {x u v : Nat} (hx : IsPrimeDivisor x) (hu : x ∣ u) (hg : u.gcd v = 1) :
      ¬ x ∣ v := by
    intro hv
    have hd := Nat.dvd_gcd hu hv
    rw [hg] at hd
    exact (Nat.ne_of_gt hx.1) (Nat.eq_one_of_dvd_one hd)
  have hpr : p ≠ r := fun eq => separate hp hpa cofactor_coprime (eq ▸ hrb)
  have hps : p ≠ s := fun eq => separate hp hpa cofactor_coprime (eq ▸ hsb)
  have hqr : q ≠ r := fun eq => separate hq hqa cofactor_coprime (eq ▸ hrb)
  have hqs : q ≠ s := fun eq => separate hq hqa cofactor_coprime (eq ▸ hsb)
  refine ⟨p,q,r,s,⟨hpa,hqa,hrb,hsb⟩,?_,?_⟩
  · simp [List.nodup_cons, hpq, hpr, hps, hqr, hqs, hrs]
  · intro x hx
    simp at hx
    rcases hx with e | e | e | e <;> subst x
    · exact ⟨hp, Nat.dvd_trans hpa hA, separate hp hpa first_coprime_earlier⟩
    · exact ⟨hq, Nat.dvd_trans hqa hA, separate hq hqa first_coprime_earlier⟩
    · exact ⟨hr, Nat.dvd_trans hrb hB, separate hr hrb second_coprime_earlier⟩
    · exact ⟨hs, Nat.dvd_trans hsb hB, separate hs hsb second_coprime_earlier⟩

#print axioms four_new_primes

end E1052Simultaneous
