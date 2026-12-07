import Core
import Forest
import LargeExponent

namespace E1052Fourth

theorem no_fourth_core {a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a) (ho : Odd a)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h41 : 41 ∈ S)
    (bal : (1+2^a)*(1+3^4)*(∏ p ∈ S,(1+p)) = 2^(a+1)*3^4*(∏ p ∈ S,p)) : False := by
  obtain ⟨T,hT,equation⟩ := strip_core ha primes h41 bal
  have small := small_exponents hT equation
  have h9 : 9 ≤ a := by
    obtain ⟨n,hn⟩ := ho
    omega
  exact exclude_large h9 (fun p hp => (hT p hp).1) equation (forest_abundance (terminal_budget ho hT equation) hT equation)

end E1052Fourth
