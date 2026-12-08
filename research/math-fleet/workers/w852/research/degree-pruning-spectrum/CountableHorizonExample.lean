import PrescribedHorizons
import PruningRealization

/-! A rayless graph with one neighbor of each exact finite lifetime at threshold ℵ₀. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

private def natRank : Option ℕ → Ordinal
  | none => ω
  | some n => n

private def spoke (n : ℕ) : List (Option ℕ × ℕ) := [(some n,0)]

private theorem spoke_injective : Function.Injective spoke := by
  intro i j eq
  have pair : ((some i,0) : Option ℕ × ℕ) = (some j,0) := (List.cons.inj eq).1
  exact Option.some.inj (congrArg Prod.fst pair)

/-- At κ = ℵ₀ all finite horizons may be winnable even though each exact
finite lifetime occurs at only one neighbor and no neighbor wins forever. -/
theorem countable_threshold_one_neighbor_per_horizon :
    ∃ (V : Type) (G : SimpleGraph V) (r : V), ¬ OrdinalRay.HasRay G ∧
      (∀ n : ℕ, wins ℵ₀ G.neighborSet n r) ∧
      (∀ n : ℕ, #(exactHorizonNeighbors ℵ₀ G.neighborSet r n) = 1) ∧
      ∀ w ∈ G.neighborSet r, ∃ n : ℕ, ¬ wins ℵ₀ G.neighborSet n w := by
  let V := List (Option ℕ × ℕ)
  let G : SimpleGraph V := word_graph natRank none
  let r : V := []
  let F (n : ℕ) : Set V := {spoke n}
  have fills (j : Option ℕ) (a : Ordinal) (h : a < natRank j) : ∃ i, natRank i = a := by
    have finite : a < ω := by
      cases j with
      | none => exact h
      | some n => exact h.trans (Ordinal.natCast_lt_omega0 n)
    obtain ⟨n,eq⟩ := Ordinal.lt_omega0.mp finite
    exact ⟨some n,eq.symm⟩
  have lifetime (n k : ℕ) : wins ℵ₀ G.neighborSet k (spoke n) ↔ k ≤ n := by
    rw [wins_iff_layer]
    change spoke n ∈ layer ℵ₀ (wordNeighbors (B := ℕ) natRank none) Set.univ (k : Ordinal) ↔ _
    rw [word_profile ℵ₀ le_rfl (by simp) natRank none fills]
    change (k : Ordinal) ≤ (n : Ordinal) ↔ k ≤ n
    simp
  have correct (n : ℕ) : F n ⊆ exactHorizonNeighbors ℵ₀ G.neighborSet r n := by
    rintro w (eq : w = spoke n)
    subst w
    refine ⟨Or.inl ⟨some n,0,rfl,Ordinal.natCast_lt_omega0 n⟩,
      (lifetime n n).mpr le_rfl,?_⟩
    intro win
    exact (Nat.not_succ_le_self n) ((lifetime n (n+1)).mp win)
  have tails (n : ℕ) : ℵ₀ ≤ #(⋃ i : ℕ, F (n+i)) := by
    let ins (i : ℕ) : ⋃ j : ℕ, F (n+j) :=
      ⟨spoke (n+i),Set.mem_iUnion.mpr ⟨i,rfl⟩⟩
    have inject : Function.Injective ins := by
      intro i j eq
      have same : n+i = n+j := spoke_injective (congrArg Subtype.val eq)
      omega
    simpa using Cardinal.mk_le_of_injective inject
  let keep := ⋃ n : ℕ, F n
  let H := thinAtRoot G r keep
  have off (n : ℕ) : spoke n ≠ r := by simp [spoke,r]
  have good (n : ℕ) : wins ℵ₀ H.neighborSet n r := by
    cases n with
    | zero => trivial
    | succ n =>
      apply (thinAtRoot_wins_succ le_rfl G r keep n).mpr
      apply (tails n).trans (Cardinal.mk_le_mk_of_subset ?_)
      intro w mem
      obtain ⟨i,(eq : w = spoke (n+i))⟩ := Set.mem_iUnion.mp mem
      subst w
      exact ⟨⟨(correct (n+i) rfl).1,Set.mem_iUnion.mpr ⟨n+i,rfl⟩⟩,
        (lifetime (n+i) n).mpr (by omega)⟩
  refine ⟨V,H,r,thinAtRoot_rayless G r keep (word_rayless natRank none),good,?_,?_⟩
  · intro n
    have singleton : exactHorizonNeighbors ℵ₀ H.neighborSet r n = {spoke n} := by
      rw [show H = thinAtRoot G r keep from rfl,exact_horizon_after_root_thinning le_rfl]
      ext w
      constructor
      · rintro ⟨exactWin,selected⟩
        obtain ⟨i,(eq : w = spoke i)⟩ := Set.mem_iUnion.mp selected
        subst w
        have lower := (lifetime i n).mp exactWin.2.1
        have upper : ¬ n+1 ≤ i := fun h => exactWin.2.2 ((lifetime i (n+1)).mpr h)
        have same : i = n := by omega
        simp [same]
      · intro eq
        have e : w = spoke n := eq
        subst w
        exact ⟨correct n rfl,Set.mem_iUnion.mpr ⟨n,rfl⟩⟩
    rw [singleton,Cardinal.mk_singleton]
  · intro w edge
    change w ∈ (thinAtRoot G r keep).neighborSet r at edge
    rw [thinAtRoot_neighbors] at edge
    obtain ⟨n,(eq : w = spoke n)⟩ := Set.mem_iUnion.mp edge.2
    subst w
    refine ⟨n+1,fun win => (correct n rfl).2.2 ?_⟩
    exact (thinAtRoot_wins_off_root le_rfl G r keep (n+1) (off n)).mp win

end DegreePruning

#print axioms DegreePruning.countable_threshold_one_neighbor_per_horizon
