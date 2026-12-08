import DonorBudget
import ResidualFull

namespace Level18Donors

/-- The finite gcd table and the multiplicative bound together constrain the
53-adic valuation supplied by components outside the listed seed divisors. -/
theorem outside {rows : List (Nat × Nat)} {m e outside : Nat}
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1 ∧
      ∃ c : Nat, v.1+1 = 2*c*53^v.2)
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (component : m ≤ e) (balance : outside + (rows.map Prod.snd).sum = e) :
    (2 ≤ rows.length → e-m+5 ≤ outside) ∧ (4 ≤ rows.length → e-m+8 ≤ outside) := by
  apply DonorBudget.outside_level18 rows m e outside _ factorization component balance
  intro v hv
  obtain ⟨hq, divisor, residue, c, form⟩ := seed v hv
  have bound := ResidualFull.exceeds1025 hq divisor residue form
  have rc := ResidualCofactor.mod_four residue form
  exact ⟨c, by omega, form⟩

end Level18Donors
