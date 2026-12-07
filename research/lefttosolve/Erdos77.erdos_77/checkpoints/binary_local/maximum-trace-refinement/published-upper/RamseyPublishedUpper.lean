import RamseyBounds
import Mathlib.Order.LiminfLimsup

open Filter SimpleGraph

namespace Erdos77Published

/-- The graph assertion in EvolvingPrograms/DiagonalRamsey,
`Challenges/Comparison/Definitions.lean` at 959f46b0. -/
def ForcesClique (k N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N),
    (∃ S : Finset (Fin N), G.IsNClique k S) ∨
    (∃ S : Finset (Fin N), Gᶜ.IsNClique k S)

theorem forcesClique_iff_diagonal_le (k N : ℕ) :
    ForcesClique k N ↔ diagonalRamsey k ≤ N := by
  constructor
  · intro force
    apply Nat.sInf_le
    intro G
    rcases force G with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp hs.not_cliqueFree)
    · exact Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp hs.not_cliqueFree)
  · intro below G
    have hcard : classicalRamsey k k ≤ (Finset.univ : Finset (Fin N)).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using below
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k Finset.univ hcard with
      ⟨s, _, hs⟩ | ⟨s, _, hs⟩
    · exact Or.inl ⟨s, hs⟩
    · exact Or.inr ⟨s, hs⟩

theorem forcing_witness_iff (k : ℕ) (x : ℝ) :
    (∃ N : ℕ, (N : ℝ) ≤ x ∧ ForcesClique k N) ↔ (diagonalRamsey k : ℝ) ≤ x := by
  constructor
  · rintro ⟨N, bound, force⟩
    have h := (forcesClique_iff_diagonal_le k N).mp force
    exact (Nat.cast_le.mpr h).trans bound
  · intro h
    exact ⟨_, h, (forcesClique_iff_diagonal_le k _).mpr le_rfl⟩

/-- Translate the forcing-witness formulation to the normalized root
used in the registered conjecture. The source premise is explicit
so that this module can be checked on its original 4.33.1 toolchain. -/
theorem eventually_root_le_of_forcing (c : ℝ) (hc : 0 ≤ c)
    (published : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ N : ℕ, (N : ℝ) ≤ c ^ k ∧ ForcesClique k N) :
    ∀ᶠ k : ℕ in atTop, Erdos77Bounds.normalizedRamseyRoot k ≤ c := by
  obtain ⟨K, hK⟩ := published
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (1 : ℕ)] with k kK k1
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have bound := (forcing_witness_iff k (c ^ k)).mp (hK k kK)
  have rooted := Real.rpow_le_rpow (Nat.cast_nonneg (diagonalRamsey k)) bound
    (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
  have collapse : (c ^ k) ^ (1 / (k : ℝ)) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
    simp [hk]
  exact rooted.trans_eq collapse

theorem limsup_root_le_of_forcing (c : ℝ) (hc : 0 ≤ c)
    (published : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ N : ℕ, (N : ℝ) ≤ c ^ k ∧ ForcesClique k N) :
    limsup Erdos77Bounds.normalizedRamseyRoot atTop ≤ c := by
  apply limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop Erdos77Bounds.normalizedRamseyRoot_nonneg)
  exact eventually_root_le_of_forcing c hc published

/-- This maps the exact rational constant in the authors' independently
specified theorem into the exact 4.33.1 normalized Ramsey root. -/
theorem limsup_at_published_literal
    (published : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ N : ℕ,
      (N : ℝ) ≤ (349135655 / 100000000 : ℝ) ^ k ∧ ForcesClique k N) :
    limsup Erdos77Bounds.normalizedRamseyRoot atTop ≤ (349135655 / 100000000 : ℝ) :=
  limsup_root_le_of_forcing _ (by norm_num) published

end Erdos77Published

#print axioms Erdos77Published.forcesClique_iff_diagonal_le
#print axioms Erdos77Published.forcing_witness_iff
#print axioms Erdos77Published.eventually_root_le_of_forcing
#print axioms Erdos77Published.limsup_root_le_of_forcing
#print axioms Erdos77Published.limsup_at_published_literal
