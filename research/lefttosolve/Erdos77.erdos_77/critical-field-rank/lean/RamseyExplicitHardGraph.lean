module
public import RamseyClassicalMomentCriterion
public import RamseyCliqueListBridge
public import ErdosFirstMomentExternal

public section
namespace Erdos77CriticalFieldRank

open Erdos77FactorRigidity

/-- Erdős's classical random coloring, with the integer first-moment
cutoff 2t+4, gives an actual two-color clique avoider on k·2^t vertices. -/
theorem exists_explicit_avoider (t k : ℕ) (hk : 2*t+4≤k) :
    ∃ G : SimpleGraph (Fin (k*2^t)), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  obtain ⟨c,sym,avoid⟩ := ProbMethodCombinatorics.exists_coloring_no_isMonochromatic
    (k*2^t) k (by omega) (Erdos77RamseyEntropy.classical_moment_witness t k hk)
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

/-- The same graph works simultaneously over every coefficient field.
The diagonal is free, and row and column factors need not coincide. -/
theorem exists_simultaneously_hard_avoider (t k : ℕ) (hk : 2*t+4≤k) :
    ∃ G : SimpleGraph (Fin (k*2^t)), G.CliqueFree k ∧ Gᶜ.CliqueFree k ∧
      ∀ (K : Type) [Lean.Grind.Field K] (M : Fin (k*2^t) → Fin (k*2^t) → K) (r : ℕ),
      FactorRankAtMost r M →
      (∀ x y,x≠y → (G.Adj x y → M x y=1) ∧ (¬G.Adj x y → M x y=0)) → t<r := by
  classical
  obtain ⟨G,red,blue⟩ := exists_explicit_avoider t k hk
  refine ⟨G,red,blue,?_⟩
  intro K field M r factor entries
  apply cliqueFree_host_forces_width G k t r (by omega) red blue
    (by simp only [Fintype.card_fin,le_refl]) M factor
  intro x y ne
  by_cases edge : G.Adj x y
  · simpa only [if_pos edge] using (entries x y ne).1 edge
  · simpa only [if_neg edge] using (entries x y ne).2 edge

end Erdos77CriticalFieldRank

#print axioms Erdos77CriticalFieldRank.exists_explicit_avoider
#print axioms Erdos77CriticalFieldRank.exists_simultaneously_hard_avoider
