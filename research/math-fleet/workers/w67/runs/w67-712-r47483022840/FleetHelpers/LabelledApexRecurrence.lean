import FleetHelpers.ApexReconstruction

namespace FleetHelpers.LabelledApexRecurrence
open Finset FleetHelpers.ApexReconstruction
variable {V W : Type*}

def rename (e : V ≃ W) (H : Finset (Finset V)) :=
  H.map (Finset.mapEmbedding e.toEmbedding).toEmbedding

theorem cliqueIff (e : V ≃ W) (H : Finset (Finset V)) (r k : Nat) :
    (rename e H).ContainsCompleteHypergraph r k ↔ H.ContainsCompleteHypergraph r k := by
  constructor
  · rintro ⟨Q,size,full⟩
    obtain ⟨P,rfl⟩ := e.finsetCongr.surjective Q
    refine ⟨P,by simpa using size,?_⟩
    simpa only [Equiv.finsetCongr_apply,powersetCard_map,rename,map_subset_map] using full
  · rintro ⟨P,size,full⟩
    refine ⟨P.map e.toEmbedding,by simpa using size,?_⟩
    simpa only [powersetCard_map,rename,map_subset_map] using full

theorem uniformRename (e : V ≃ W) (H : Finset (Finset V)) (r : Nat) (u : H.IsUniform r) :
    (rename e H).IsUniform r := by
  intro P hp
  obtain ⟨Q,hQ,rfl⟩ := mem_map.mp hp
  exact (card_map _).trans (u Q hQ)

variable [Fintype V] [Fintype W]

theorem transportLe (e : V ≃ W) (r k : Nat) :
    (cores V r k).sup card ≤ (cores W r k).sup card := by
  classical
  apply Finset.sup_le
  intro F h
  obtain ⟨u,s⟩ := (memCores _ r k).mp h
  have mem := (memCores (rename e F) r k).mpr ⟨uniformRename e F _ u,fun q => s ((cliqueIff e F _ _).mp q)⟩
  calc
    F.card = (rename e F).card := (card_map _).symm
    _ ≤ _ := Finset.le_sup (f:=card) mem

theorem equivMaximum (e : V ≃ W) (r k : Nat) :
    (cores V r k).sup card = (cores W r k).sup card :=
  le_antisymm (transportLe e r k) (transportLe e.symm r k)

theorem upstream (n r k : Nat) (rk : r ≤ k) :
    Hypergraph.cliqueExtremalNumber (n+1) (r+1) (k+1) =
      (cores (Fin n) r k).sup (fun F => value F r k rk) := by
  classical
  let e : Fin (n+1) ≃ Unit ⊕ Fin n := Fintype.equivOfCardEq (by simp [Nat.add_comm])
  calc
    Hypergraph.cliqueExtremalNumber (n+1) (r+1) (k+1) = (cores (Fin (n+1)) r k).sup card := by
      unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber cores FleetHelpers.ApexTransversal.ground
      apply congrArg (fun s : Finset (Finset (Finset (Fin (n+1)))) => s.sup card)
      ext F
      simp
    _ = (cores (Unit ⊕ Fin n) r k).sup card := equivMaximum e r k
    _ = _ := recurrence r k rk

end FleetHelpers.LabelledApexRecurrence
