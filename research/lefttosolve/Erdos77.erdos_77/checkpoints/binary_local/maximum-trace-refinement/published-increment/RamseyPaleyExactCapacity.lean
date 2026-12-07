import RamseyPaleySharpActual
import RamseyPaleyAutomatonRate
import RamseyPaleyIndexedAutomaton
import Mathlib.Order.Lattice.Nat

namespace Erdos77PaleySharp

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyAutomaton
open Filter
open scoped Topology

/-- Orders of ordinary zero-error codes for the prescribed twelve actual vertices
and ten actual witness rows. Each pair of active words has a separating coordinate. -/
def orders (s : ℕ) : Set ℕ := {n | ∃ W : ℕ → ℕ → ℕ,
    (∀ i, i<n → ∀ j, j<s → W i j∈outside) ∧
    ∀ i, i<n → ∀ k, k<n → i≠k → ∃ j, j<s ∧ hit (W i j) (W k j)=false}

noncomputable def packingNumber (s : ℕ) : ℕ := sSup (orders s)

private theorem bound_of_mem {s n : ℕ} (h : n ∈ orders s) : (n:ℝ) ≤ (2+Real.sqrt 5)^s := by
  obtain ⟨W,valid,separate⟩ := h
  exact actual_upper n s W valid separate

private theorem bounded (s : ℕ) : BddAbove (orders s) := by
  refine ⟨⌈(2+Real.sqrt 5)^s⌉₊, ?_⟩
  intro n hn
  exact_mod_cast (bound_of_mem hn).trans (Nat.le_ceil _)

/-- At every word length the maximum is attained, and the explicit deterministic
automaton supplies at least half the exact exponential upper bound. -/
theorem maximum_sandwich (s : ℕ) : packingNumber s ∈ orders s ∧
    count s ≤ packingNumber s ∧
    (1/2:ℝ)*(2+Real.sqrt 5)^s ≤ (packingNumber s:ℝ) ∧
    (packingNumber s:ℝ) ≤ (2+Real.sqrt 5)^s := by
  have hmem : count s ∈ orders s := indexed_realization s
  have hmax : packingNumber s ∈ orders s := Nat.sSup_mem ⟨_,hmem⟩ (bounded s)
  have hl : count s ≤ packingNumber s := le_csSup (bounded s) hmem
  have hl' : (count s:ℝ) ≤ packingNumber s := by exact_mod_cast hl
  exact ⟨hmax,hl,(automaton_sandwich s).1.trans hl',bound_of_mem hmax⟩

/-- Exact exponential rate of ordinary codes on this fixed Paley witness system.
The five-cycle contribution is Lovász's sqrt(5); the two isolated letters add 2. -/
theorem packing_rate :
    Tendsto (fun s : ℕ => (packingNumber s:ℝ)^(s:ℝ)⁻¹) atTop (𝓝 (2+Real.sqrt 5)) := by
  have hb : 0 ≤ 2+Real.sqrt 5 := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' automaton_rate
    (tendsto_const_nhds (x := 2+Real.sqrt 5))
  · filter_upwards with s
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (maximum_sandwich s).2.1)
      (inv_nonneg.mpr (Nat.cast_nonneg s))
  · filter_upwards [eventually_ne_atTop 0] with s hs
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (maximum_sandwich s).2.2.2
      (inv_nonneg.mpr (Nat.cast_nonneg s))
    simpa only [Real.pow_rpow_inv_natCast hb hs] using h

end Erdos77PaleySharp

#print axioms Erdos77PaleySharp.maximum_sandwich
#print axioms Erdos77PaleySharp.packing_rate
