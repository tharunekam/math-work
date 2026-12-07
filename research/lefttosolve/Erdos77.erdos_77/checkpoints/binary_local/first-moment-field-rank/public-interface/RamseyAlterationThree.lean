module
public import RamseyAlterationCriterion
public import RamseyBounds
public import RamseyCliqueListBridge
public import ErdosAlterationColoringExternal

public section
namespace Erdos77CriticalFieldRank

open Erdos77FactorRigidity

/-- Erdős's 1961 alteration, with the integer
cutoff 2t+3, gives an actual two-color clique avoider on k·2^t vertices. -/
theorem exists_altered_avoider (t k : ℕ) (hk : 2*t+3≤k) :
    ∃ G : SimpleGraph (Fin (k*2^t)), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  let q := 2^t
  have eq : (k+1)*q=k*q+q := by rw [Nat.add_mul,Nat.one_mul]
  have allow : ((k+1)*q)-(k*q)=q := by omega
  have budget := Erdos77RamseyEntropy.scaled_alteration_budget t k hk
  obtain ⟨c,sym,avoid⟩ := ProbMethodCombinatorics.exists_coloring_by_alteration
    (k*q) ((k+1)*q) k (by omega) (by omega)
    (by simpa only [allow] using budget)
  let G : SimpleGraph (Fin (k*2^t)) :=
    { Adj := fun x y => x≠y ∧ c x y=true
      symm := ⟨fun x y h => ⟨h.1.symm,(sym y x).trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨G,?_,?_⟩
  · intro S hit
    apply avoid S hit.card_eq
    exact ⟨true,fun x hx y hy ne => (hit.isClique hx hy ne).2⟩
  · intro S hit
    apply avoid S hit.card_eq
    refine ⟨false,?_⟩
    intro x hx y hy ne
    have off : ¬G.Adj x y := (hit.isClique hx hy ne).2
    cases edge : c x y with
    | false => rfl
    | true => exact (off ⟨ne,edge⟩).elim

theorem scaled_alteration_three (t k : ℕ) (scale : 2*t+3≤k) :
    k*2^t<SimpleGraph.diagonalRamsey k := by
  obtain ⟨G,red,blue⟩ := exists_altered_avoider t k scale
  apply Nat.lt_of_not_ge
  intro large
  exact Erdos77Bounds.diagonalRamsey_property_of_card k
    (by simpa only [Fintype.card_fin] using large) G ⟨red,blue⟩

/-- The same graph works simultaneously over every coefficient field.
The diagonal is free, and row and column factors need not coincide. -/
theorem exists_altered_hard_avoider (t k : ℕ) (hk : 2*t+3≤k) :
    ∃ G : SimpleGraph (Fin (k*2^t)), G.CliqueFree k ∧ Gᶜ.CliqueFree k ∧
      ∀ (K : Type) [Lean.Grind.Field K] (M : Fin (k*2^t) → Fin (k*2^t) → K) (r : ℕ),
      FactorRankAtMost r M →
      (∀ x y,x≠y → (G.Adj x y → M x y=1) ∧ (¬G.Adj x y → M x y=0)) → t<r := by
  classical
  obtain ⟨G,red,blue⟩ := exists_altered_avoider t k hk
  refine ⟨G,red,blue,?_⟩
  intro K field M r factor entries
  apply cliqueFree_host_forces_width G k t r (by omega) red blue
    (by simp only [Fintype.card_fin,le_refl]) M factor
  intro x y ne
  by_cases edge : G.Adj x y
  · simpa only [if_pos edge] using (entries x y ne).1 edge
  · simpa only [if_neg edge] using (entries x y ne).2 edge

end Erdos77CriticalFieldRank

#print axioms Erdos77CriticalFieldRank.exists_altered_avoider
#print axioms Erdos77CriticalFieldRank.exists_altered_hard_avoider

#print axioms Erdos77CriticalFieldRank.scaled_alteration_three
