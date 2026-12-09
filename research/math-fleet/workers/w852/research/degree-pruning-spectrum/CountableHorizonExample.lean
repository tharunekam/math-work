import HorizonCardinalProfiles

/-! The exact-fiber theorem at uncountable cofinality is sharp at ℵ₀. -/

namespace DegreePruning

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- A rayless root can win every finite game at κ = ℵ₀ with precisely
one neighbor of each finite lifetime and no neighbor surviving forever. -/
theorem countable_threshold_one_neighbor_per_horizon :
    ∃ (V : Type) (G : SimpleGraph V) (r : V), ¬ OrdinalRay.HasRay G ∧
      (∀ n : ℕ, wins ℵ₀ G.neighborSet n r) ∧
      (∀ n : ℕ, #(exactHorizonNeighbors ℵ₀ G.neighborSet r n) = 1) ∧
      ∀ w ∈ G.neighborSet r, ∃ n : ℕ, ¬ wins ℵ₀ G.neighborSet n w := by
  let S (_ : ℕ) : Set ℕ := {0}
  have tails (n : ℕ) : ℵ₀ ≤ #({z : ℕ × ℕ | n ≤ z.1 ∧ z.2 ∈ S z.1} : Set (ℕ × ℕ)) := by
    let ins (i : ℕ) : {z : ℕ × ℕ | n ≤ z.1 ∧ z.2 ∈ S z.1} :=
      ⟨(n+i,0),by exact ⟨by omega,rfl⟩⟩
    have inj : Function.Injective ins := by
      intro i j eq
      have sums : n+i = n+j := congrArg (fun z => z.val.1) eq
      omega
    simpa using Cardinal.mk_le_of_injective inj
  obtain ⟨V,G,r,rayless,win,size,finite⟩ :=
    rayless_realizes_horizon_cardinals (κ := ℵ₀) le_rfl (by simp) S tails
  exact ⟨V,G,r,rayless,win,fun n => (size n).trans (Cardinal.mk_singleton _),finite⟩

end DegreePruning

#print axioms DegreePruning.countable_threshold_one_neighbor_per_horizon
