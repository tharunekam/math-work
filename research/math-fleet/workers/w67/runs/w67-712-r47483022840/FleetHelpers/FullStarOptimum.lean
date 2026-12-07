import FleetHelpers.PartialFullStar

namespace FleetHelpers.FullStarOptimum
open Finset FleetHelpers.TwoColourCompletion FleetHelpers.FullStarColourNecessity
open FleetHelpers.PartialFullStar FleetHelpers.FullStarDeficit FleetHelpers.FullStarStability

variable {V : Type*} [Fintype V] [DecidableEq V]

def budget (F : Finset (Finset V)) (d : ℕ) : Prop :=
  ∃ (paint : Finset V→Bool) (U : Finset (Finset V)),U⊆pairs ∧ U.card≤d ∧ mixedOff F paint U

theorem bounded (F : Finset (Finset V)) (u : F.IsUniform 3) : ∃ d : ℕ,budget F d := by
  classical
  refine ⟨(pairs (V:=V)).card,fun _ => false,pairs,subset_rfl,le_rfl,?_⟩
  intro T ht b
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp (u T ht)
  have c : ({x,y} : Finset V).card=2 := by simp [xy]
  refine ⟨{x,y},mem_powersetCard.mpr ⟨?_,c⟩,Or.inl (mem_powersetCard.mpr ⟨subset_univ _,c⟩)⟩
  rw [eq]
  simp

noncomputable def deficiency (F : Finset (Finset V)) (u : F.IsUniform 3) : ℕ := by
  classical
  exact Nat.find (bounded F u)

theorem optimalBudget (F : Finset (Finset V)) (u : F.IsUniform 3) : budget F (deficiency F u) := by
  classical
  exact Nat.find_spec (bounded F u)

theorem minimal (F : Finset (Finset V)) (u : F.IsUniform 3) {d : ℕ}
    (h : budget F d) : deficiency F u≤d := by
  classical
  exact Nat.find_min' (bounded F u) h

/-- No extension of a prescribed ordinary family exceeds capacity less its
finite pair-colouring obstruction number. -/
theorem universal (F : Finset (Finset V)) (u : F.IsUniform 3)
    (G : Finset (Finset (Enlarged V))) (unif : G.IsUniform 3)
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (full : ∀ v : V,two v∈G) (oldEq : base G=F) :
    G.card+deficiency F u≤F.card+(Fintype.card V).choose 2+Fintype.card V := by
  classical
  have mixed := mixedUnused G safe
  rw [oldEq] at mixed
  have cut := minimal F u (show budget F (unused G).card from
    ⟨red G,unused G,sdiff_subset,le_rfl,mixed⟩)
  have cap := exactCount G unif safe full
  rw [oldEq] at cap
  omega

/-- The same finite bound is attained for every safe prescribed ordinary core. -/
theorem attained (F : Finset (Finset V)) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) :
    ∃ G : Finset (Finset (Enlarged V)), G.IsUniform 3 ∧ ¬G.ContainsCompleteHypergraph 3 4 ∧
    (∀ v : V,two v∈G) ∧ base G=F ∧ G.card+deficiency F u=F.card+(Fintype.card V).choose 2+Fintype.card V := by
  obtain ⟨G,unif,noTet,full,oldEq,size⟩ :=
    (prescribedLossIff F u safe (deficiency F u)).mpr (optimalBudget F u)
  exact ⟨G,unif,noTet,full,oldEq,le_antisymm (universal F u G unif noTet full oldEq) size⟩

#print axioms bounded
#print axioms optimalBudget
#print axioms minimal
#print axioms universal
#print axioms attained
end FleetHelpers.FullStarOptimum
