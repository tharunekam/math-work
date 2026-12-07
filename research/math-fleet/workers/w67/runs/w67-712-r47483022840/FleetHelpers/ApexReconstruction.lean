import FleetHelpers.ApexTransversal

namespace FleetHelpers.ApexReconstruction
open Finset FleetHelpers.ApexTransversal
variable {V : Type*} [Fintype V] [DecidableEq V]

def corePart (G : Finset (Finset (Unit ⊕ V))) : Finset (Finset V) :=
  univ.filter (fun T => old T ∈ G)

def linkPart (G : Finset (Finset (Unit ⊕ V))) : Finset (Finset V) :=
  univ.filter (fun T => apex T ∈ G)

theorem rebuild (G : Finset (Finset (Unit ⊕ V))) :
    attachLink (corePart G) (linkPart G) = G := by
  ext E
  have eqn := E.toLeft_disjSum_toRight
  rcases unitCases E.toLeft with h | h
  · rw [h] at eqn
    change old E.toRight = E at eqn
    calc
      E ∈ attachLink (corePart G) (linkPart G) ↔ old E.toRight ∈ attachLink (corePart G) (linkPart G) := by rw [eqn]
      _ ↔ E.toRight ∈ corePart G := oldMem _ _ _
      _ ↔ old E.toRight ∈ G := by simp [corePart]
      _ ↔ E ∈ G := by rw [eqn]
  · rw [h] at eqn
    change apex E.toRight = E at eqn
    calc
      E ∈ attachLink (corePart G) (linkPart G) ↔ apex E.toRight ∈ attachLink (corePart G) (linkPart G) := by rw [eqn]
      _ ↔ E.toRight ∈ linkPart G := apexMem _ _ _
      _ ↔ apex E.toRight ∈ G := by simp [linkPart]
      _ ↔ E ∈ G := by rw [eqn]

theorem coreUniform (G : Finset (Finset (Unit ⊕ V))) (r : Nat) (u : G.IsUniform (r+1)) :
    (corePart G).IsUniform (r+1) := by
  intro P h
  have m : old P ∈ G := (mem_filter.mp h).2
  simpa [old] using u (old P) m

theorem linkUniform (G : Finset (Finset (Unit ⊕ V))) (r : Nat) (u : G.IsUniform (r+1)) :
    (linkPart G).IsUniform r := by
  intro P h
  have m : apex P ∈ G := (mem_filter.mp h).2
  simpa [apex,Nat.add_comm] using u (apex P) m

theorem coreSafe (G : Finset (Finset (Unit ⊕ V))) (r k : Nat)
    (s : ¬G.ContainsCompleteHypergraph (r+1) (k+1)) :
    ¬(corePart G).ContainsCompleteHypergraph (r+1) (k+1) := by
  exact ((safeIff (corePart G) (linkPart G) r k).mp (by rwa [rebuild])).1

open scoped Classical in
noncomputable def cores (V : Type*) [Fintype V] (r k : Nat) : Finset (Finset (Finset V)) :=
  ((ground (V:=V) (r+1)).powerset).filter (fun H => ¬H.ContainsCompleteHypergraph (r+1) (k+1))

omit [DecidableEq V] in
theorem memCores (F : Finset (Finset V)) (r k : Nat) :
    F ∈ cores V r k ↔ F.IsUniform (r+1) ∧ ¬F.ContainsCompleteHypergraph (r+1) (k+1) := by
  classical
  simp only [cores,mem_filter,mem_powerset]
  refine and_congr_left fun _ => ?_
  constructor
  · intro sub E hE
    exact (mem_powersetCard.mp (sub hE)).2
  · intro u E hE
    exact mem_powersetCard.mpr ⟨subset_univ _,u E hE⟩

noncomputable def value (F : Finset (Finset V)) (r k : Nat) (rk : r ≤ k) :=
  F.card + (Fintype.card V).choose r - deficit F r k rk

theorem upper (G : Finset (Finset (Unit ⊕ V))) (r k : Nat) (rk : r ≤ k)
    (u : G.IsUniform (r+1)) (s : ¬G.ContainsCompleteHypergraph (r+1) (k+1)) :
    G.card ≤ value (corePart G) r k rk := by
  have bound := sharpUpper (corePart G) (linkPart G) r k rk (linkUniform G r u) (by rwa [rebuild])
  rw [rebuild] at bound
  unfold value
  omega

theorem attained (F : Finset (Finset V)) (r k : Nat) (rk : r ≤ k)
    (mem : F ∈ cores V r k) :
    ∃ G ∈ cores (Unit ⊕ V) r k, G.card = value F r k rk := by
  obtain ⟨u,s⟩ := (memCores _ r k).mp mem
  obtain ⟨L,_,unif,safe,count⟩ := sharpAttainment F r k rk u s
  refine ⟨attachLink F L,(memCores _ r k).mpr ⟨unif,safe⟩,?_⟩
  unfold value
  omega

theorem recurrence (r k : Nat) (rk : r ≤ k) :
    (cores (Unit ⊕ V) r k).sup card =
      (cores V r k).sup (fun F => value F r k rk) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro G h
    obtain ⟨u,s⟩ := (memCores _ r k).mp h
    have mem := (memCores _ r k).mpr ⟨coreUniform G r u,coreSafe G r k s⟩
    exact (upper G r k rk u s).trans (Finset.le_sup (f:=fun F => value F r k rk) mem)
  · apply Finset.sup_le
    intro F mem
    obtain ⟨G,hG,eqn⟩ := attained F r k rk mem
    rw [←eqn]
    exact Finset.le_sup (f:=card) hG

end FleetHelpers.ApexReconstruction
