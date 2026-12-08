import SeedSuffixCubic
import SeedSuffixComponent

/-! The cubic donor cap strengthens two valuation deficits for the actual seed rows. -/
namespace SeedSuffixCubicComponent

section

variable {rows : List (Nat × Nat)} {m : Nat}
variable (positive : 0 < m)
variable (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
variable (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1 = 2*c*53^v.2)
variable (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)

include positive seed form factorization

/-- The seed hypotheses identify a zero row and give the residual coefficient
bound and the proven progression lower bound for this row. -/
theorem inputs : ∃ p, (p,0) ∈ rows ∧ 34359738370 ≤ p ∧ DonorBudget.LargeResiduals rows := by
  obtain ⟨p, marked, _, _⟩ := SeedProductResidue.zero_row positive factorization form
  obtain ⟨large, divisor, residue⟩ := seed (p,0) marked
  refine ⟨p, marked, SeedProgressionBound.divisor_lower_bound large residue divisor, ?_⟩
  intro v hv
  obtain ⟨c, h⟩ := form v hv
  obtain ⟨big, dvd, congr⟩ := seed v hv
  have size := ResidualFull.exceeds1025 big dvd congr h
  have mod := ResidualCofactor.mod_four congr h
  exact ⟨c, by omega, h⟩

/-- The pure component leaves at least 37 valuation units. A triple component
with the stronger lower bound on marked rows leaves at least 42. -/
theorem component :
    (m = 262144 → (rows.map Prod.snd).sum + 37 ≤ m) ∧
    ((∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) →
      m = 786432 → (rows.map Prod.snd).sum + 42 ≤ m) := by
  obtain ⟨p, marked, lower, residuals⟩ := inputs positive seed form factorization
  constructor
  · rintro rfl
    obtain ⟨t, walk, budget, total⟩ :=
      SeedSuffixCubic.from_rows factorization residuals marked lower
    have deficit := SeedSuffixCubic.pure walk budget
    omega
  · intro stronger
    rintro rfl
    obtain ⟨t, walk, budget, total⟩ :=
      SeedSuffixCubic.from_rows factorization residuals marked (stronger p marked)
    have deficit := SeedSuffixCubic.triple_large walk budget
    omega

theorem outside {e out : Nat} (included : m ≤ e)
    (balance : out + (rows.map Prod.snd).sum = e) :
    (m = 262144 → e-m+37 ≤ out) ∧
    ((∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) → m = 786432 → e-m+42 ≤ out) := by
  obtain ⟨pure, triple⟩ := component positive seed form factorization
  exact ⟨fun h => by have := pure h; omega,
    fun larger h => by have := triple larger h; omega⟩

/-- If the valuations are even in the pure sector, the deficit is even and
the ordinary lower bound of 37 therefore improves to 38. -/
theorem outside_pure_even {e out : Nat} (pure : m = 262144)
    (even : ∀ v ∈ rows, v.2 % 2 = 0)
    (included : m ≤ e) (balance : out + (rows.map Prod.snd).sum = e) :
    e-m+38 ≤ out := by
  have evenSum (xs : List (Nat × Nat)) (all : ∀ v ∈ xs, v.2 % 2 = 0) :
      (xs.map Prod.snd).sum % 2 = 0 := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      have head := all a (List.mem_cons_self ..)
      have tail := ih (fun v hv => all v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons, List.sum_cons]
      omega
  have parity := evenSum rows even
  have gap := (component positive seed form factorization).1 pure
  omega

end
end SeedSuffixCubicComponent
