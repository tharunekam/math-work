import SecondWeightBound
import QuadraticLower

/-! Residual hypotheses for the registered root after the two quadratic
lower-skeleton counts and the binary second-weight completion theorem. -/
namespace W112.ResidualReduction

open OMA.S_mo_364725 W112.Quantitative

abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

def missingRidges {m : ℕ} (X : Family m) (n : ℕ) : Family m :=
  Finset.univ.filter (fun r : Face m => r.card=n ∧ r ∉ X)

def HasBadPairStar {m : ℕ} (X : Family m) (n : ℕ) : Prop :=
  ∃ e : Face m, e.card=n-1 ∧ e ∉ X ∧ ∀ q ∈ eᶜ.powersetCard 2, e ∪ q ∈ badCofaces X n

def HasOddObstruction {m : ℕ} (X : Family m) (n : ℕ) : Prop :=
  ∃ W : Family m, W.Nonempty ∧ (∀ r ∈ W, r.card=n ∧ r ∉ X) ∧
    (W112.oddCofaces n W).Nonempty ∧ W112.oddCofaces n W ⊆ badCofaces X n

/-- R2.H1 restricted to the two counting obstructions and an actual
bad two-exterior-vertex star on an absent codimension-two face. -/
def LowerResidual : Prop :=
  ∀ (n m : ℕ) (X : Family m), 4≤n → n+4 ≤ m →
    3*(m-n) ≤ (missingRidges X n).card →
    (m-n+2).choose 2 ≤ (missingRidges X n).card →
    (m-n+1).choose 2 ≤ (badCofaces X n).card → HasBadPairStar X n →
    IsComplex X → HasDim X n → (∀ v : Fin m, {v} ∈ X) → Acyclic X →
    (∀ s : Face m, s.card=2 → s ∈ X) →
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n-1 → s ∈ Y

/-- R2.H2 restricted to more than the binary second-weight number of bad
cofaces and an actual nonzero odd obstruction on missing ridges. -/
def TopResidual : Prop :=
  ∀ (n m : ℕ) (X : Family m), 3≤n → n+4 ≤ m →
    3*(m-n) ≤ (missingRidges X n).card →
    2*(m-n)-1 ≤ (badCofaces X n).card → HasOddObstruction X n →
    IsComplex X → HasDim X n → (∀ v : Fin m, {v} ∈ X) → Acyclic X →
    (∀ s : Face m, s.card=n-1 → s ∈ X) →
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y

theorem lower_to_R2 (h : LowerResidual) : OMA.R_mo_364725_R2.H1 := by
  classical
  intro n m X hn room baseline hX hd verts ac edges
  by_cases manyR : (m-n+2).choose 2 ≤ (missingRidges X n).card
  · by_cases manyD : (m-n+1).choose 2 ≤ (badCofaces X n).card
    · by_cases star : HasBadPairStar X n
      · exact h n m X hn room baseline manyR manyD star hX hd verts ac edges
      · apply W112.QuadraticLower.extend_lower_of_no_bad_pair_star (by omega) hX hd ac
        intro e de miss
        by_contra! blocked
        exact star ⟨e,de,miss,blocked⟩
    · exact W112.QuadraticLower.extend_lower_of_binomial_bound (by omega) hX hd ac (by omega)
  · apply W112.QuadraticLower.extend_lower_of_missing_ridge_count (by omega) hX hd ac
    exact Nat.lt_of_not_ge manyR

theorem top_to_R2 (h : TopResidual) : OMA.R_mo_364725_R2.H2 := by
  classical
  intro n m X hn room baseline hX hd verts ac lower
  by_cases manyD : 2*(m-n)-1 ≤ (badCofaces X n).card
  · rcases W112.MaximalObstruction.extension_or_odd_obstruction (by omega) hX hd ac with yes | odd
    · exact yes
    · exact h n m X hn room baseline manyD odd hX hd verts ac lower
  · exact W112.SecondWeight.registered_extension_of_second_weight_bound (by omega) hX hd verts ac (by omega)

/-- The two explicitly restricted residual hypotheses imply the exact original
registered theorem through the accepted reduction R2. -/
theorem main : LowerResidual → TopResidual → type_of% @OMA.S_mo_364725.main :=
  fun lo hi => OMA.R_mo_364725_R2.main (lower_to_R2 lo) (top_to_R2 hi)

end W112.ResidualReduction
