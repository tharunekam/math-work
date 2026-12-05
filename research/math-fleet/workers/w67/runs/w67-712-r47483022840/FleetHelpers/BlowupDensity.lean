import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Ring.Real
import FleetHelpers.BlowupCount

namespace FleetHelpers

open Filter
open scoped Topology

/-- For `r ≤ k` the empty family is clique-free, so the finite supremum
defining the registered extremal number is achieved by an admissible family. -/
theorem exists_cliqueExtremalNumber_family (m : ℕ) {r k : ℕ} (hrk : r ≤ k) :
    ∃ H : Finset (Finset (Fin m)), H.IsUniform r ∧
      ¬ H.ContainsCompleteHypergraph r k ∧ H.card = Hypergraph.cliqueExtremalNumber m r k := by
  classical
  let E := (Finset.univ : Finset (Fin m)).powersetCard r
  let P := fun H : Finset (Finset (Fin m)) ↦ ¬ H.ContainsCompleteHypergraph r k
  let A := @Finset.filter _ P (fun H ↦ Classical.propDecidable (P H)) E.powerset
  have hempty : (∅ : Finset (Finset (Fin m))) ∈ A := by
    apply (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    rintro ⟨S, hS, hcover⟩
    obtain ⟨e, he⟩ := Finset.powersetCard_nonempty.mpr (show r ≤ S.card by omega)
    exact Finset.notMem_empty e (hcover he)
  obtain ⟨H, hHA, hmax⟩ := Finset.exists_mem_eq_sup A ⟨∅, hempty⟩ Finset.card
  obtain ⟨hsub, hfree⟩ := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hHA
  refine ⟨H, ?_, hfree, hmax.symm⟩
  intro e he
  exact (Finset.mem_powersetCard.mp ((Finset.mem_powerset.mp hsub) he)).2

/-- Blow up an actual maximizing finite family. -/
theorem extremal_mul_pow_le_extremal_mul (m t : ℕ) {r k : ℕ}
    (hr : 2 ≤ r) (hrk : r ≤ k) :
    Hypergraph.cliqueExtremalNumber m r k * t ^ r ≤
      Hypergraph.cliqueExtremalNumber (m * t) r k := by
  obtain ⟨H, hu, hf, hc⟩ := exists_cliqueExtremalNumber_family m hrk
  simpa only [hc] using Blowup.balanced_count_le_extremal H hu hf hr hrk t

/-- Denominator-free finite density bound for any admissible base family. -/
theorem family_factorial_mul_choose_le_extremal {m r k : ℕ}
    (H : Finset (Finset (Fin m))) (hu : H.IsUniform r)
    (hf : ¬ H.ContainsCompleteHypergraph r k) (hr : 2 ≤ r) (hrk : r ≤ k) (t : ℕ) :
    (r.factorial * H.card) * (m * t).choose r ≤
      m ^ r * Hypergraph.cliqueExtremalNumber (m * t) r k := by
  calc
    (r.factorial * H.card) * (m * t).choose r =
        H.card * (r.factorial * (m * t).choose r) := by ac_rfl
    _ = H.card * (m * t).descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ H.card * (m * t) ^ r := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = m ^ r * (H.card * t ^ r) := by rw [mul_pow]; ac_rfl
    _ ≤ m ^ r * Hypergraph.cliqueExtremalNumber (m * t) r k :=
      Nat.mul_le_mul_left _ (Blowup.balanced_count_le_extremal H hu hf hr hrk t)

/-- A single finite clique-free family gives a lower bound on every limit
of the registered normalized extremal counts. -/
theorem blowupDensity_le_of_tendsto {m r k : ℕ} {d : ℝ}
    (H : Finset (Finset (Fin m))) (hu : H.IsUniform r)
    (hf : ¬ H.ContainsCompleteHypergraph r k) (hr : 2 ≤ r) (hrk : r ≤ k)
    (hd : Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 d)) :
    (r.factorial : ℝ) * H.card / (m : ℝ) ^ r ≤ d := by
  by_cases hm : m = 0
  · have hz : (m : ℝ) ^ r = 0 := by simp [hm, show r ≠ 0 by omega]
    rw [hz, div_zero]
    exact ge_of_tendsto' hd (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hmul : Tendsto (fun t : ℕ ↦ m * t) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b, ?_⟩
    intro t ht
    exact ht.trans (by simpa using Nat.mul_le_mul_right t (show 1 ≤ m by omega))
  apply ge_of_tendsto (hd.comp hmul)
  filter_upwards [eventually_ge_atTop r] with t ht
  have hpow : 0 < (m : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr (show 0 < m by omega)) _
  have hrt : r ≤ m * t := ht.trans (by simpa using Nat.mul_le_mul_right t (show 1 ≤ m by omega))
  have hbin : (0 : ℝ) < ((m * t).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrt)
  change (r.factorial : ℝ) * H.card / (m : ℝ) ^ r ≤
    (Hypergraph.cliqueExtremalNumber (m * t) r k : ℝ) / (m * t).choose r
  apply (div_le_div_iff₀ hpow hbin).mpr
  rw [mul_comm (Hypergraph.cliqueExtremalNumber (m * t) r k : ℝ) _]
  exact_mod_cast family_factorial_mul_choose_le_extremal H hu hf hr hrk t

/-- In particular, the exact `m`-vertex extremal count gives a certified
finite lower bound for the limiting density, including `m = 0`. -/
theorem extremalDensity_le_of_tendsto (m : ℕ) {r k : ℕ} {d : ℝ}
    (hr : 2 ≤ r) (hrk : r ≤ k)
    (hd : Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
      atTop (𝓝 d)) :
    (r.factorial : ℝ) * (Hypergraph.cliqueExtremalNumber m r k : ℝ) / (m : ℝ) ^ r ≤ d := by
  obtain ⟨H, hu, hf, hc⟩ := exists_cliqueExtremalNumber_family m hrk
  simpa only [hc] using blowupDensity_le_of_tendsto H hu hf hr hrk hd

end FleetHelpers
