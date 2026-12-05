import FleetHelpers.CliqueEndpoints
import FleetHelpers.DeCaenDensity
import FleetHelpers.SidorenkoDensity
import FleetHelpers.Convergence

/-! de Caen's general upper bound on the Turán density of a complete uniform hypergraph.
Together with Sidorenko's cyclic construction, this bounds the registered density for every
admissible pair of parameters. -/

namespace FleetHelpers.DeCaenBound

open Finset FleetHelpers.CliqueDegrees FleetHelpers.CliqueRecursion FleetHelpers.CliqueEndpoints
open FleetHelpers.Erdos712

theorem family_bound {n k a : ℕ} (hak : a < k) (hkn : k ≤ n)
    (H : Finset (Finset (Fin n))) (hu : H.IsUniform (a+1))
    (hf : ¬ H.ContainsCompleteHypergraph (a+1) k) :
    ((n+1-k : ℕ) : ℝ) ≤ ((k-1).choose a : ℝ)*((n-a : ℕ) : ℝ)*
      (1-(H.card : ℝ)/(n.choose (a+1) : ℝ)) := by
  obtain ⟨t,low,high,nonempty,last⟩ := largest (a := a) (by omega) H hf
  have sub : H ⊆ (univ : Finset (Fin n)).powersetCard (a+1) :=
    fun E he => mem_powersetCard.mpr ⟨subset_univ _,hu E he⟩
  have cap : H.card ≤ n.choose (a+1) := by simpa using card_le_card sub
  apply FleetHelpers.DeCaenRecurrence.finite (average H (a+1)) (by omega) cap low high last
    (start (by omega) H hu)
  intro s hs ht
  cases s with
  | zero => omega
  | succ j =>
    have h := adjacent (H := H) (r := a+1) (t := j) (nonempty j (by omega)) (nonempty (j+1) ht)
    simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,
      show j+2-(a+1) = j+1-a by omega] using h

theorem finite {n k a : ℕ} (hak : a < k) (hkn : k ≤ n) :
    ((n+1-k : ℕ) : ℝ) ≤ ((k-1).choose a : ℝ)*((n-a : ℕ) : ℝ)*(1-edgeDensity n k (a+1)) := by
  obtain ⟨H,hu,hf,size⟩ := FleetHelpers.exists_cliqueExtremalNumber_family n (show a+1 ≤ k by omega)
  simpa only [edgeDensity,size] using family_bound hak hkn H hu hf

theorem finite_integer {n k a : ℕ} (hak : a < k) (hkn : k ≤ n) :
    (n+1-k)*n.choose (a+1) ≤ (k-1).choose a*(n-a)*
      (n.choose (a+1)-Hypergraph.cliqueExtremalNumber n (a+1) k) := by
  apply FleetHelpers.DeCaenRecurrence.integer_form (by omega) (extremal_le_choose (n := n) (r := a+1) (k := k))
  exact finite hak hkn

theorem density_upper {k r : ℕ} {d : ℝ} (hr : 0 < r) (hrk : r ≤ k) (hd : HasDensity k r d) :
    d ≤ 1-1/((k-1).choose (r-1) : ℝ) := by
  have eq : r-1+1 = r := by omega
  apply FleetHelpers.DeCaenRecurrence.density_of_finite (by omega : r-1 < k) (eq.symm ▸ hd)
  exact fun _ h => finite (by omega) h

theorem sidorenko_deCaen_interval {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    ∃ d : ℝ, HasDensity k r d ∧
      1-(((r-1 : ℕ) : ℝ)/((k-1 : ℕ) : ℝ))^(r-1) ≤ d ∧
      d ≤ 1-1/((k-1).choose (r-1) : ℝ) := by
  obtain ⟨d,hd⟩ := exists_density k r
  exact ⟨d,hd,FleetHelpers.SidorenkoDensity.sidorenko_density hr hrk hd,
    density_upper (by omega) hrk hd⟩

end FleetHelpers.DeCaenBound
