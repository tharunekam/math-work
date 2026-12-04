module

public import Positive
import all Positive

public section

namespace A154258

/-- A finite local test. The third index includes M itself so a prime modulus
can occur as its own exceptional prime divisor. -/
def LocalCertificate (M r d : ℕ) : Prop :=
  ∃ (s t : Fin (d + 2)) (a : Fin (M + 1)), 1 < s.val ∧ 1 < t.val ∧
    (Odd (Nat.fib s.val) ∨ Odd (Nat.fib t.val)) ∧
    (a.val.Coprime M ∨ (a.val.Prime ∧ Odd a.val ∧ a.val ∣ M)) ∧
    a.val + Nat.fib s.val + Nat.fib t.val ^ 2 ≡ r [MOD M]

private theorem bounded_index {M d : ℕ} (hd : 0 < d)
    (hperiod : ∀ i k : ℕ, Nat.fib (i + d * k) ≡ Nat.fib i [MOD M])
    (i : ℕ) (hi : 1 < i) :
    ∃ j : Fin (d + 2), 1 < j.val ∧ Nat.fib j.val ≡ Nat.fib i [MOD M] := by
  let j := 2 + (i - 2) % d
  have hj : j < d + 2 := by dsimp [j]; have := Nat.mod_lt (i - 2) hd; omega
  have he : j + d * ((i - 2) / d) = i := by
    dsimp [j]
    have := Nat.mod_add_div (i - 2) d
    omega
  have hh := hperiod j ((i - 2) / d)
  rw [he] at hh
  exact ⟨⟨j, hj⟩, by change 1 < 2 + (i - 2) % d; omega, hh.symm⟩

/-- In each class, infinitude is equivalent to a check over two bounded
index windows and M+1 candidate residues. This accepts exceptional prime
divisors exactly when they support a representation in the class. -/
theorem infinite_iff_local_certificate {M r d : ℕ} (hM : M ≠ 0) (hd : 0 < d)
    (hperiod : ∀ i k : ℕ, Nat.fib (i + d * k) ≡ Nat.fib i [MOD 2 * M]) :
    Set.Infinite {n : ℕ | n ≡ r [MOD M] ∧ Rep n} ↔ LocalCertificate M r d := by
  rw [infinite_iff_nonempty hM]
  constructor
  · rintro ⟨n, hnr, p, s, t, hp, hpo, hs, ht, ho, hsum⟩
    obtain ⟨s', hs', hfs⟩ := bounded_index hd hperiod s hs
    obtain ⟨t', ht', hft⟩ := bounded_index hd hperiod t ht
    have parity {v w : ℕ} (hc : v ≡ w [MOD 2 * M]) (hw : Odd w) : Odd v := by
      rw [Nat.odd_iff] at hw ⊢
      exact Eq.trans (hc.of_dvd (dvd_mul_right 2 M)) hw
    have ho' := ho.imp (parity hfs) (parity hft)
    have hrep {a : ℕ} (hap : a ≡ p [MOD M]) :
        a + Nat.fib s'.val + Nat.fib t'.val ^ 2 ≡ r [MOD M] := by
      rw [← hsum] at hnr
      exact ((hap.add (hfs.of_dvd (dvd_mul_left M 2))).add
        ((hft.of_dvd (dvd_mul_left M 2)).pow 2)).trans hnr
    by_cases hdiv : p ∣ M
    · exact ⟨s', t', ⟨p, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdiv)⟩,
        hs', ht', ho', Or.inr ⟨hp, hpo, hdiv⟩, hrep Nat.ModEq.rfl⟩
    · have hcop := hp.coprime_iff_not_dvd.mpr hdiv
      have hap := Nat.mod_modEq p M
      exact ⟨s', t', ⟨p % M, by have := Nat.mod_lt p (Nat.pos_of_ne_zero hM); omega⟩,
        hs', ht', ho', Or.inl (hap.gcd_eq.trans hcop), hrep hap⟩
  · rintro ⟨s, t, a, hs, ht, ho, (ha | ⟨hp, hpo, _⟩), hr⟩
    · obtain ⟨n, _, hnr, hn⟩ := unbounded_of_coprime_shift hM ha hs ht ho hr 0
      exact ⟨n, hnr, hn⟩
    · exact ⟨a.val + Nat.fib s.val + Nat.fib t.val ^ 2, hr,
        a.val, s.val, t.val, hp, hpo, hs, ht, ho, rfl⟩

end A154258

#print axioms A154258.infinite_iff_local_certificate
