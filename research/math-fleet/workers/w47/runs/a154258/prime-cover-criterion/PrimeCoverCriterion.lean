module

public import LocalCriterion
import all LocalCriterion

@[expose] public section

namespace A154258.Criterion

/-- Every admissible Fibonacci shift agrees with the target class at some
prime divisor of the modulus. The prime may depend on both indices. -/
def PrimeDivisorCover (M r : ℕ) : Prop :=
  ∀ s t : ℕ, 1 < s → 1 < t → (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) →
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ Nat.fib s + Nat.fib t^2 ≡ r [MOD q]

/-- A search for a covering system of prime residues is exactly a search
for an unsupported class in the local criterion. -/
theorem unsupported_iff_primeDivisorCover {M r : ℕ} (hM : 0 < M) :
    Unsupported M r ↔ PrimeDivisorCover M r := by
  constructor
  · intro hu s t hs ht ho
    let u := Nat.fib s + Nat.fib t^2
    -- This representative satisfies a+u = M*u+r without truncated subtraction in u.
    let a := r + (M-1)*u
    have he : a+u = M*u+r := by
      dsimp only [a]
      rw [Nat.add_assoc, ← Nat.succ_mul, show (M-1).succ = M by omega, Nat.add_comm]
    have hm : a+u ≡ r [MOD M] := by
      rw [he]
      exact Nat.ModEq.modulus_mul_add
    have hn : ¬a.Coprime M := by
      intro hc
      exact hu ⟨a,s,t,hc,hs,ht,ho,by simpa only [Nat.add_assoc, u] using hm⟩
    obtain ⟨q,hq,hqa,hqM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hz : a ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hqa
    have hsft : u ≡ a+u [MOD q] := by simpa only [Nat.zero_add] using hz.symm.add_right u
    exact ⟨q,hq,hqM,hsft.trans (hm.of_dvd hqM)⟩
  · intro hcover
    rintro ⟨a,s,t,ha,hs,ht,ho,hm⟩
    obtain ⟨q,hq,hqM,hsft⟩ := hcover s t hs ht ho
    let u := Nat.fib s + Nat.fib t^2
    have hm' : a+u ≡ r [MOD M] := by simpa only [u, Nat.add_assoc] using hm
    have hz : a+u ≡ 0+u [MOD q] := by
      simpa only [Nat.zero_add] using (hm'.of_dvd hqM).trans hsft.symm
    have hqa := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' u hz)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,hqM⟩) ha

/-- The set of prime divisors and the target residues at those primes determine
support. In particular, prime-power exponents carry no extra covering data. -/
theorem unsupported_congr_prime_divisors {M N r r' : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hprimes : ∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∣ N))
    (hres : ∀ q : ℕ, q.Prime → q ∣ M → r ≡ r' [MOD q]) :
    Unsupported M r ↔ Unsupported N r' := by
  rw [unsupported_iff_primeDivisorCover hM, unsupported_iff_primeDivisorCover hN]
  constructor
  · intro hc s t hs ht ho
    obtain ⟨q,hq,hd,hr⟩ := hc s t hs ht ho
    exact ⟨q,hq,(hprimes q hq).mp hd,hr.trans (hres q hq hd)⟩
  · intro hc s t hs ht ho
    obtain ⟨q,hq,hd,hr⟩ := hc s t hs ht ho
    have hd' := (hprimes q hq).mpr hd
    exact ⟨q,hq,hd',hr.trans (hres q hq hd').symm⟩

/-- A complete counterexample progression exists precisely when a positive
modulus admits one of these prime-divisor coverings. -/
theorem exists_progression_iff_exists_primeDivisorCover :
    (∃ b d, CounterexampleProgression b d) ↔ ∃ M r, 0 < M ∧ PrimeDivisorCover M r := by
  rw [exists_progression_iff_exists_unsupported]
  constructor
  · rintro ⟨M,r,hM,hu⟩
    exact ⟨M,r,hM,(unsupported_iff_primeDivisorCover hM).mp hu⟩
  · rintro ⟨M,r,hM,hc⟩
    exact ⟨M,r,hM,(unsupported_iff_primeDivisorCover hM).mpr hc⟩

end A154258.Criterion

#print axioms A154258.Criterion.unsupported_iff_primeDivisorCover
#print axioms A154258.Criterion.unsupported_congr_prime_divisors
#print axioms A154258.Criterion.exists_progression_iff_exists_primeDivisorCover
