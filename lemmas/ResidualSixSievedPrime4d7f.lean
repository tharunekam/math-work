import ResidualSixSievedSound4d7f
import ResidualSixPrimeLists4d7f

namespace ResidualEffectiveBound

/-- An actual odd prime passes the additional trial divisors used at early nodes. -/
theorem earlyPrimeTest_of_prime4d7f {p : Nat} (hp : oddPrimeDivisors4d7f p) :
    earlyPrimeTest4d7f p = true := by
  apply List.all_eq_true.mpr
  intro d mem
  have bound : earlySmallPrimes4d7f.all (fun x => decide (1 < x)) = true := by decide
  have gt : 1 < d := of_decide_eq_true (List.all_eq_true.mp bound d mem)
  by_cases hz : p % d = 0
  · rcases hp.2.2 d (Nat.dvd_of_mod_eq_zero hz) with one | isPrime
    · omega
    · simp [isPrime]
  · simp [hz]

/-- The stronger interval search still excludes every physical prime support. -/
theorem mem_low_of_sieved_band4d7f {N k a : Nat} {ps : List Nat} (hk : 1 ≤ k)
    (h : sixPrimeListResidual4d7f N k a ps)
    (cert : sievedBandSix4d7f earlyPrimeTest4d7f (2^72) 6 (2^(k-1)) N 3 = true) :
    (a,ps) ∈ (List.range 72).flatMap (sixSlice4d7f N k) := by
  by_cases below : a < 72
  · exact six_list_mem_below h below
  obtain ⟨ha,len,prime,order,balance⟩ := h
  have scale : (2:Nat)^72 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  apply False.elim
  apply exclude_sieved_band4d7f (Nat.pow_pos (by decide)) (by decide) scale len _ order
    (six_coprime_of_odd_prime_list ps prime order) ((residual_dyadic_balance_iff hk ha).mp balance) cert
  intro p hp
  have ok := six_allowed_of_odd_prime (prime p hp)
  exact ⟨ok.1,ok.2,earlyPrimeTest_of_prime4d7f (prime p hp)⟩

end ResidualEffectiveBound
#print axioms ResidualEffectiveBound.mem_low_of_sieved_band4d7f
