import SeedProductResidue
import NonDonorBudget
import ResidualFull

namespace SeedProductBudget

/-- The seed component supplies its own zero-exponent row. The second pair
of bounds uses the separately stated lower bound on the seed factors. -/
theorem outside {rows : List (Nat × Nat)} {m e outside : Nat} (positive : 0 < m)
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1 ∧
      ∃ c : Nat, v.1+1 = 2*c*53^v.2)
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (component : m ≤ e) (balance : outside + (rows.map Prod.snd).sum = e) :
    ((2 ≤ rows.length → e-m+6 ≤ outside) ∧ (4 ≤ rows.length → e-m+10 ≤ outside)) ∧
    ((∀ v ∈ rows, 786432000000002 ≤ v.1) →
      (2 ≤ rows.length → e-m+11 ≤ outside) ∧ (4 ≤ rows.length → e-m+15 ≤ outside)) := by
  obtain ⟨p, marked, _, _⟩ := SeedProductResidue.zero_row positive factorization
    (fun v hv => (seed v hv).2.2.2)
  have residuals : DonorBudget.LargeResiduals rows := by
    intro v hv
    obtain ⟨hq, divisor, residue, c, form⟩ := seed v hv
    have bound := ResidualFull.exceeds1025 hq divisor residue form
    have rc := ResidualCofactor.mod_four residue form
    exact ⟨c, by omega, form⟩
  obtain ⟨weak, strong⟩ :=
    NonDonorBudget.outside_level18 rows m e outside p residuals marked factorization component balance
  obtain ⟨greater, _, congr, _⟩ := seed (p,0) marked
  change 1 < p at greater
  change p % 524288 = 1 at congr
  exact ⟨weak (by omega), fun lower => strong (lower (p,0) marked)⟩

end SeedProductBudget
