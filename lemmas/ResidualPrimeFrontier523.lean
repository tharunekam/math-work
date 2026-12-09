import ResidualPrimeFrontierRemaining
import ResidualOddPrime1996070

/-! The large prime divisor of an admissible odd exponent is at least 523. -/

namespace ResidualOddChains6070

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem primes_before_523 : ∀ i : Fin 523, Nat.Prime i.val → 199 ≤ i.val → i.val%6=1 →
    i.val=199 ∨ i.val=277 ∨ i.val=313 ∨ i.val=433 ∨ i.val=457 ∨ i.val ∈ [211, 223, 229, 241, 271, 283, 307, 331, 337, 349, 367, 373, 379, 397, 409, 421, 439, 463, 487, 499] := by decide

theorem residual_prime_at_least_523 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) (large : 127 < a) :
    ∃ p : ℕ, p.Prime ∧ 523 ≤ p ∧ p%6=1 ∧ p ∣ a := by
  obtain ⟨p,hp,lb,res,hd⟩ := residual_prime_at_least_199 S ha hq avoid pr supply bal large
  refine ⟨p,hp,?_,res,hd⟩
  by_contra! bad
  have options := primes_before_523 ⟨p,bad⟩ hp lb res
  change p=199 ∨ p=277 ∨ p=313 ∨ p=433 ∨ p=457 ∨ p ∈ [211, 223, 229, 241, 271, 283, 307, 331, 337, 349, 367, 373, 379, 397, 409, 421, 439, 463, 487, 499] at options
  rcases options with rfl | rfl | rfl | rfl | rfl | mem
  · exact index_199_excluded S ha hq avoid pr supply bal hd
  · exact index_277_excluded S ha hq avoid pr supply bal hd
  · exact index_313_excluded S ha hq avoid pr supply bal hd
  · exact index_433_excluded S ha hq avoid pr supply bal hd
  · exact index_457_excluded S ha hq avoid pr supply bal hd
  · exact direct_indices_through_499 S ha hq avoid pr supply bal mem hd

end ResidualOddChains6070
