import FormalConjectures.ErdosProblems.«854»
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-! A finite incidence certificate for the canonical count of distinct gap lengths.
The analytic sieve supplies its site, multiplicity and second-moment bounds. -/

namespace WheelDistinctLengths

def distance (v : ℕ × ℕ) : ℕ := max v.1 v.2 - min v.1 v.2

def differences (A : Finset ℕ) : Finset ℕ := A.offDiag.image distance

def multiplicity (A : Finset ℕ) (d : ℕ) : ℕ :=
  (A.offDiag.filter fun v => distance v = d).card

theorem total_multiplicity (A : Finset ℕ) :
    ∑ d ∈ differences A, multiplicity A d = A.card*A.card-A.card := by
  calc
    _ = A.offDiag.card := (Finset.card_eq_sum_card_image distance A.offDiag).symm
    _ = _ := Finset.offDiag_card _

theorem canonical_count_bound {A : Finset ℕ} {m scale second : ℕ} (weight : ℕ → ℕ)
    (realized : ∀ v ∈ A.offDiag, distance v ∈ Erdos854.gapSet m)
    (cap : ∀ d ∈ differences A, multiplicity A d ≤ scale*weight d)
    (energy : ∑ d ∈ differences A, (weight d)^2 ≤ second) :
    (A.card*A.card-A.card)^2 ≤ scale^2 * ((Erdos854.gapSet m).card * second) := by
  let D := differences A
  have card : D.card ≤ (Erdos854.gapSet m).card := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    exact realized v hv
  have mass : A.card*A.card-A.card ≤ scale * ∑ d ∈ D, weight d := by
    rw [← total_multiplicity A, Finset.mul_sum]
    exact Finset.sum_le_sum cap
  have moment : (∑ d ∈ D, weight d)^2 ≤ D.card * ∑ d ∈ D, (weight d)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℕ)) weight
  calc
    _ ≤ (scale * ∑ d ∈ D, weight d)^2 := Nat.pow_le_pow_left mass _
    _ = scale^2 * (∑ d ∈ D, weight d)^2 := Nat.mul_pow _ _ _
    _ ≤ scale^2 * (D.card * ∑ d ∈ D, (weight d)^2) := Nat.mul_le_mul_left _ moment
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul card energy)

#print axioms total_multiplicity
#print axioms canonical_count_bound

end WheelDistinctLengths
