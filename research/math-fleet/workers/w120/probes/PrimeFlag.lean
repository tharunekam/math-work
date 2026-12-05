import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

private def smallPrimeBits : ℕ := 21120004936653797289958996836891782508097199337656493839345182062015381233175407211930446342316

private def smallPrimorial : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210

private def primeFlag (p : ℕ) : Bool :=
  if p < 317 then Nat.testBit smallPrimeBits p else decide (p.gcd smallPrimorial = 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem smallPrimeBit_sound :
    ∀ q : Fin 317, Nat.testBit smallPrimeBits q.val = true → q.val.Prime := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem smallPrime_dvd_primorial :
    ∀ q : Fin 317, q.val.Prime → q.val ∣ smallPrimorial := by
  decide +kernel

private theorem primeFlag_sound {p : ℕ} (hp : p < 100000) (h : primeFlag p = true) :
    p.Prime := by
  by_cases hs : p < 317
  · exact smallPrimeBit_sound ⟨p, hs⟩ (by simpa [primeFlag, hs] using h)
  · have hcop : Nat.Coprime p smallPrimorial := by
      simpa [primeFlag, hs, Nat.Coprime] using h
    by_contra notprime
    have hsq := Nat.minFac_sq_le_self (n := p) (by omega) notprime
    have hq : p.minFac < 317 := by
      by_contra hlt
      have hge : 317 ≤ p.minFac := Nat.le_of_not_lt hlt
      have := Nat.mul_self_le_mul_self hge
      rw [pow_two] at hsq
      omega
    have qprime : p.minFac.Prime := Nat.minFac_prime (by omega)
    exact qprime.ne_one (Nat.eq_one_of_dvd_coprimes hcop (Nat.minFac_dvd p)
      (smallPrime_dvd_primorial ⟨p.minFac, hq⟩ qprime))
