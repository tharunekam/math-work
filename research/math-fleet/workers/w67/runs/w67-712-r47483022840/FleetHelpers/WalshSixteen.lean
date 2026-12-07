import FleetHelpers.BlowupCount

namespace FleetHelpers.WalshSixteen
open Finset

private def entry (a b : ℕ) : ℕ :=
  ((a%2)*(b%2)+(a/2%2)*(b/2%2)+(a/4%2)*(b/4%2))%2

def accept (e : Finset (Fin 16)) : Bool :=
  let rows := e.filter fun i => i.val<8
  let cols := e.filter fun i => 8≤i.val
  if rows.card=1 ∨ rows.card=3 then true
  else if rows.card=2 then decide ((∑ i ∈ rows, ∑ j ∈ cols, entry i.val (j.val-8))%2=1)
  else false

def graph : Finset (Finset (Fin 16)) := (univ.powersetCard 4).filter fun e => accept e = true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count : graph.card=1344 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blocks_five : ∀ S ∈ (univ : Finset (Fin 16)).powersetCard 5,
    ∃ e ∈ S.powersetCard 4, accept e = false := by decide +kernel

theorem lower : 1344 ≤ Hypergraph.cliqueExtremalNumber 16 4 5 := by
  classical
  have hu : graph.IsUniform 4 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
  have hf : ¬graph.ContainsCompleteHypergraph 4 5 := by
    rintro ⟨S,sz,covers⟩
    obtain ⟨e,inside,absent⟩ := blocks_five S (mem_powersetCard.mpr ⟨subset_univ _,sz⟩)
    have yes : accept e = true := (mem_filter.mp (covers inside)).2
    simp [absent] at yes
  simpa only [count] using
    FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl (Fin 16)) graph hu hf

end FleetHelpers.WalshSixteen
