import CertifiedSeedBudget
import NonDonorBudget
import SeedSortedBudget

/-! Uniform bounds on the valuation supplied outside each level-18 seed component. -/
namespace SeedUniformBudget

/-- For either component, bound the valuation that all seed rows can supply,
independently of the number of rows. -/
theorem component {rows : List (Nat × Nat)} {m : Nat} (positive : 0 < m)
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
    (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1 = 2*c*53^v.2)
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod) :
    (m = 262144 → (rows.map Prod.snd).sum + 32 ≤ m) ∧
    (m = 786432 → (rows.map Prod.snd).sum + 36 ≤ m) := by
  obtain ⟨p, marked, _, _⟩ := SeedProductResidue.zero_row positive factorization form
  obtain ⟨p_big, p_dvd, p_residue⟩ := seed (p,0) marked
  have lower : 34359738370 ≤ p :=
    SeedProgressionBound.divisor_lower_bound p_big p_residue p_dvd
  have residuals : DonorBudget.LargeResiduals rows := by
    intro v hv
    obtain ⟨c, h⟩ := form v hv
    obtain ⟨large, divisor, residue⟩ := seed v hv
    have size := ResidualFull.exceeds1025 large divisor residue h
    have congr := ResidualCofactor.mod_four residue h
    exact ⟨c, by omega, h⟩
  have row_bounds : ∀ v ∈ rows, 53^v.2 ≤ v.1 ∧ 53^v.2 ∣ v.1+1 := by
    intro v hv
    obtain ⟨c, hc, h⟩ := residuals v hv
    exact SeedValuationSplit.row_bounds (by omega) h
  have prod_bound := SeedValuationSplit.valuation_product rows (fun v hv => (row_bounds v hv).1)
  have power_pos : 0 < 53^(rows.map Prod.snd).sum := Nat.pow_pos (by decide)
  have sum_le : (rows.map Prod.snd).sum ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 53)).mp
    omega
  obtain ⟨t, count, growth⟩ := SeedSortedBudget.growth_bound positive factorization row_bounds
    sum_le ⟨(p,0), marked, rfl⟩
  have product := NonDonorBudget.distinguished_product_bound rows p 34359738370
    residuals marked lower
  have budget : 2*34359738370*2057^(rows.length-1)*53^(rows.map Prod.snd).sum ≤ 53^m+1 :=
    calc
      _ = 2*(34359738370*2057^(rows.length-1)*53^(rows.map Prod.snd).sum) := by ac_rfl
      _ ≤ 2*(rows.map Prod.fst).prod := Nat.mul_le_mul_left 2 product
      _ = _ := factorization.symm
  have total : m = (m-(rows.map Prod.snd).sum) + (rows.map Prod.snd).sum := by omega
  constructor
  · rintro rfl
    have deficit := SeedValuationGrowth.pure_marked total count growth budget
    omega
  · rintro rfl
    have deficit := SeedValuationGrowth.triple_marked total count growth budget
    omega

/-- Under the full valuation balance, the outside donors supply the difference
between e and the component exponent plus at least 32 (pure) or 36 (triple). -/
theorem outside {rows : List (Nat × Nat)} {m e outside : Nat} (positive : 0 < m)
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
    (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1 = 2*c*53^v.2)
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (included : m ≤ e) (balance : outside+(rows.map Prod.snd).sum = e) :
    (m = 262144 → e-m+32 ≤ outside) ∧ (m = 786432 → e-m+36 ≤ outside) := by
  obtain ⟨pure, triple⟩ := component positive seed form factorization
  exact ⟨fun h => by have := pure h; omega, fun h => by have := triple h; omega⟩

end SeedUniformBudget
