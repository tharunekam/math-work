import MarkedNonDonors
import ResidualFull
import SeedChildResidues

namespace SeedChildBudget

def OffClass (rows : List (Nat × Nat)) (children : Nat × Nat → List Nat) : Prop :=
  ∃ v ∈ rows, ∃ r ∈ children v, r%53 ≠ 1 ∧ r%53 ≠ 52

private def mark (v : Nat × Nat) : Bool := decide (v.1 % 53 = 50)

private theorem mark_count (rows : List (Nat × Nat)) :
    (rows.filter mark).length = SeedChildResidues.count50 (rows.map Prod.fst) := by
  induction rows with
  | nil => rfl
  | cons v rest ih =>
    by_cases h : v.1 % 53 = 50 <;>
      simp [mark, h, SeedChildResidues.count50] at ih ⊢ <;> exact ih

private theorem small_indices : ∀ k : Fin 35, (1+524288*k.val)%53 ≠ 50 := by decide +kernel

/-- The first index with 1 + 524288*k congruent to -3 modulo 53 is 35. -/
theorem class50_lower {q : Nat} (dyadic : q % 524288 = 1) (class50 : q % 53 = 50) :
    18350081 ≤ q := by
  have form := Nat.mod_add_div q 524288
  rw [dyadic] at form
  by_cases enough : 18350081 ≤ q
  · exact enough
  · have index_lt {a k : Nat} (eqn : 1+524288*k = a) (lt : ¬ 18350081 ≤ a) : k < 35 := by omega
    have small := index_lt form enough
    exact False.elim (small_indices ⟨q/524288, small⟩ ((congrArg (· % 53) form).trans class50))

/-- If every child is 1 or -1 modulo 53, three class-50 seed rows contribute
zero valuation. Any lower bound P for these rows can be used with any number
of additional rows. -/
theorem outside_of_thresholds {rows : List (Nat × Nat)} {m e outside : Nat} (positive : 0 < m)
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
    (children : Nat × Nat → List Nat)
    (form : ∀ v ∈ rows, v.1+1 = 2*(children v).prod*53^v.2)
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (component : m ≤ e) (balance : outside + (rows.map Prod.snd).sum = e) :
    OffClass rows children ∨
      ∀ P t d : Nat, (∀ v ∈ rows, v.1%53 = 50 → P ≤ v.1) →
        t ≤ rows.length-3 → 53^d+1 < 2*P^3*2057^t → e-m+(d+1) ≤ outside := by
  rcases SeedChildResidues.child_or_three positive factorization children form with child | three
  · exact Or.inl child
  right
  have residuals : DonorBudget.LargeResiduals rows := by
    intro v hv
    obtain ⟨large, divisor, residue⟩ := seed v hv
    have eqn := form v hv
    have bound := ResidualFull.exceeds1025 large divisor residue eqn
    have rc := ResidualCofactor.mod_four residue eqn
    exact ⟨(children v).prod, by omega, eqn⟩
  have count : 3 ≤ (rows.filter mark).length := (mark_count rows).symm ▸ three.2
  intro P t d lower remaining threshold
  have marks : MarkedNonDonors.ValidMarks rows mark P := by
    intro v hv hit
    have class50 : v.1 % 53 = 50 := of_decide_eq_true hit
    exact ⟨lower v hv class50, SeedChildResidues.zero_of_class50 class50 (form v hv)⟩
  have gap := MarkedNonDonors.component_gap rows mark P 3 t d m residuals marks count
    remaining factorization threshold
  omega

/-- Class-50 rows give at least 13 additional outside units, or 15 with four
seed rows. A separate lower bound on these rows gives 27 or 29 respectively. -/
theorem outside {rows : List (Nat × Nat)} {m e outside : Nat} (positive : 0 < m)
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
    (children : Nat × Nat → List Nat)
    (form : ∀ v ∈ rows, v.1+1 = 2*(children v).prod*53^v.2)
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (component : m ≤ e) (balance : outside + (rows.map Prod.snd).sum = e) :
    OffClass rows children ∨
      ((e-m+13 ≤ outside ∧ (4 ≤ rows.length → e-m+15 ≤ outside)) ∧
       ((∀ v ∈ rows, v.1%53 = 50 → 786432000000002 ≤ v.1) →
         e-m+27 ≤ outside ∧ (4 ≤ rows.length → e-m+29 ≤ outside))) := by
  rcases outside_of_thresholds positive seed children form factorization component balance with child | gap
  · exact Or.inl child
  right
  have lower (v) (hv : v ∈ rows) := class50_lower (seed v hv).2.2
  exact ⟨⟨gap 18350081 0 12 lower (Nat.zero_le _) (by decide +kernel),
            fun four => gap 18350081 1 14 lower (by omega) (by decide +kernel)⟩,
         fun extended => ⟨gap 786432000000002 0 26 extended (Nat.zero_le _) (by decide +kernel),
            fun four => gap 786432000000002 1 28 extended (by omega) (by decide +kernel)⟩⟩

end SeedChildBudget
