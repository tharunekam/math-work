import OMAStatements.S_mse_3336724

namespace MathFleet.W864

/-- For each prime factor of a witness, the complementary factor provides a
second Fermat exponent. This is the necessary condition used in inverse search. -/
theorem prime_cofactor_fermat : ∀ (k t q : ℕ), 0 < k → 0 < t → q.Prime → k^4+1=q*t →
      3^(k^4) ≡ 1 [MOD k^4+1] → 3^(t-1) ≡ 1 [MOD q] := by
  intro k t q hk ht hq hf hc
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have dq : q ∣ k^4+1 := ⟨t,hf⟩
  have reduced : 3^(k^4) ≡ 1 [MOD q] := hc.of_dvd dq
  have fieldPower : (3 : ZMod q)^(k^4) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr reduced
  have nonzero : (3 : ZMod q) ≠ 0 := by
    intro h
    have exponent : k^4 ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt hk)
    simpa [h, zero_pow exponent] using fieldPower
  have qt : (q-1+1)*t = q*t := by rw [Nat.sub_add_cancel hq.one_le]
  have exponent : k^4 = (q-1)*t+(t-1) := by
    rw [Nat.add_mul, one_mul] at qt
    omega
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  push_cast
  rw [exponent, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one nonzero, one_pow, one_mul] at fieldPower
  exact fieldPower

end MathFleet.W864
