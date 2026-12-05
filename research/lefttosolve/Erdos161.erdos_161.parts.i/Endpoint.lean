import FormalConjectures.ErdosProblems.«161»

/-! The zero-density threshold is the inverse crossing of the finite diagonal Ramsey property. -/

namespace Erdos161Endpoint

/-- At zero density the only constraint on a set of size exactly `k` is that
both colours occur. This finite inverse criterion also covers `k > n`. -/
theorem threshold_zero_le_iff (n t k : ℕ) :
    Hypergraph.balancedColoringThreshold n t 0 ≤ k ↔
      ∃ col : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), X.card = k →
        ∀ b : Bool, ∃ e ∈ X.powersetCard t, col e = b := by
  classical
  let Valid (m : ℕ) := ∃ col : Finset (Fin n) → Bool,
    ∀ X : Finset (Fin n), m ≤ X.card → ∀ b : Bool,
      let count := ((X.powersetCard t).filter (fun e => col e = b)).card
      0 < count ∧ (0 : ℝ) * (X.card.choose t : ℝ) ≤ count
  have inhabit : ({m : ℕ | Valid m} : Set ℕ).Nonempty := by
    refine ⟨n + 1, fun _ => false, fun X hX => ?_⟩
    have hle : X.card ≤ n := by simpa using X.card_le_univ
    omega
  constructor
  · intro h
    have witness : Valid (Hypergraph.balancedColoringThreshold n t 0) :=
      Nat.sInf_mem inhabit
    obtain ⟨col, hcol⟩ := witness
    refine ⟨col, fun X hX b => ?_⟩
    obtain ⟨e, he⟩ := Finset.card_pos.mp (hcol X (by omega) b).1
    exact ⟨e, Finset.mem_filter.mp he⟩
  · rintro ⟨col, hcol⟩
    apply Nat.sInf_le
    refine ⟨col, fun X hX b => ?_⟩
    obtain ⟨Y, hYX, hY⟩ := Finset.exists_subset_card_eq hX
    obtain ⟨e, he, hcolor⟩ := hcol Y hY b
    obtain ⟨heY, hcard⟩ := Finset.mem_powersetCard.mp he
    have heX := Finset.mem_powersetCard.mpr ⟨heY.trans hYX, hcard⟩
    exact ⟨Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heX, hcolor⟩⟩, by simp⟩

/-- The finite diagonal two-colour Ramsey property on `n` vertices. -/
def RamseyOn (n t k : ℕ) : Prop :=
  ∀ col : Finset (Fin n) → Bool, ∃ X : Finset (Fin n), X.card = k ∧
    ∃ b : Bool, ∀ e ∈ X.powersetCard t, col e = b

/-- The zero threshold exceeds `k` exactly when all colourings force a
monochromatic `k`-set. Thus its generalized inverse is the Ramsey crossing. -/
theorem ramseyOn_iff_lt_threshold (n t k : ℕ) :
    RamseyOn n t k ↔ k < Hypergraph.balancedColoringThreshold n t 0 := by
  classical
  rw [← not_le, threshold_zero_le_iff]
  constructor
  · rintro hr ⟨col, hcol⟩
    obtain ⟨X, hX, b, hb⟩ := hr col
    obtain ⟨e, he, hne⟩ := hcol X hX (!b)
    rw [hb e he] at hne
    cases b <;> contradiction
  · intro h col
    by_contra! noMono
    apply h
    refine ⟨col, fun X hX b => ?_⟩
    obtain ⟨e, he, hne⟩ := noMono X hX (!b)
    refine ⟨e, he, ?_⟩
    cases b <;> cases hv : col e <;> simp_all

end Erdos161Endpoint

#print axioms Erdos161Endpoint.ramseyOn_iff_lt_threshold
