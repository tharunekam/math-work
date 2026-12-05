import ResidualReduction
import StoppingShadows
import StoppingComponents

namespace W112.SharpResidual
open OMA.S_mo_364725 W112.ResidualReduction W112.Quantitative
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

/-- The lower residual on the original mesh after the second stopping weight
and its first two exact Kruskal–Katona shadows. -/
def Lower : Prop :=
  ∀ (n m : ℕ) (X : Family m), 4≤n → n+4 ≤ m →
    2*(m-(n-1)) ≤ (W112.StoppingFamilies.missing X (n-1)).card →
    (m-n+1)*(m-n+1) ≤ (missingRidges X n).card →
    (m-n+2).choose 3+(m-n+1).choose 3 ≤ (badCofaces X n).card →
    HasBadPairStar X n → ¬ W112.StoppingComponents.SmallComponents X (n-1) →
    IsComplex X → HasDim X n → (∀ v : Fin m, {v} ∈ X) → Acyclic X →
    (∀ s : Face m, s.card=2 → s ∈ X) →
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n-1 → s ∈ Y

theorem lower_to_checked (h : Lower) : W112.ResidualReduction.LowerResidual := by
  intro n m X hn room _ _ _ star hX hd vertices ac edges
  by_cases large : 2*(m-(n-1)) ≤ (W112.StoppingFamilies.missing X (n-1)).card
  · by_cases square : (m-n+1)*(m-n+1) ≤ (missingRidges X n).card
    · by_cases cubic : (m-n+2).choose 3+(m-n+1).choose 3 ≤ (badCofaces X n).card
      · by_cases grouped : W112.StoppingComponents.SmallComponents X (n-1)
        · have result := W112.StoppingComponents.extend_layer_of_small_components (d:=n-2) hX hd ac (by omega) (by omega)
          have shift : n-2+1=n-1 := by omega
          rw [shift] at result
          exact result grouped
        · exact h n m X hn room large square cubic star grouped hX hd vertices ac edges
      · exact W112.StoppingShadows.extend_lower_of_shadow_bounds (by omega) hX hd ac (Or.inr (by omega))
    · exact W112.StoppingShadows.extend_lower_of_shadow_bounds (by omega) hX hd ac (Or.inl (Nat.lt_of_not_ge square))
  · have eq : n-2+1=n-1 := by omega
    have enough := W112.StoppingFamilies.extend_layer_of_few_missing (d:=n-2) hX hd ac (by omega) (by omega)
    rw [eq] at enough
    exact enough (Nat.lt_of_not_ge large)

/-- The top residual requires both the binary obstruction and a large
connected group of absent ridges on the original vertices. -/
def Top : Prop :=
  ∀ (n m : ℕ) (X : Family m), 3≤n → n+4≤ m →
    3*(m-n)≤(missingRidges X n).card →
    2*(m-n)-1≤(W112.Quantitative.badCofaces X n).card → HasOddObstruction X n →
    ¬ W112.StoppingComponents.SmallComponents X n →
    IsComplex X → HasDim X n → (∀ v : Fin m, {v} ∈ X) → Acyclic X →
    (∀ s : Face m, s.card=n-1 → s∈X) →
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s∈Y

theorem top_to_checked (h : Top) : W112.ResidualReduction.TopResidual := by
  intro n m X hn room base large odd hX hd vertices ac lower
  by_cases grouped : W112.StoppingComponents.SmallComponents X n
  · exact W112.StoppingComponents.registered_extension_of_small_components (by omega) hX hd ac grouped
  · exact h n m X hn room base large odd grouped hX hd vertices ac lower

theorem main : Lower → Top → type_of% @OMA.S_mo_364725.main :=
  fun lo hi => W112.ResidualReduction.main (lower_to_checked lo) (top_to_checked hi)

end W112.SharpResidual
