import FleetHelpers.CoveringDuality
import Mathlib

namespace FleetHelpers.ElevenRankEight
open Finset FleetHelpers.CoveringDuality
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

/-- A four-triple minimum cover of a five-set together with the one-factorization of K₆. -/
def blocks : Family 11 := {{0,1,2},
  {0,1,3},
  {0,1,4},
  {2,3,4},
  {0,5,10},
  {0,6,9},
  {0,7,8},
  {1,6,10},
  {1,5,7},
  {1,8,9},
  {2,7,10},
  {2,6,8},
  {2,5,9},
  {3,8,10},
  {3,7,9},
  {3,5,6},
  {4,9,10},
  {4,5,8},
  {4,6,7}}

theorem size : blocks.card=19 := by decide

theorem uniform : blocks.IsUniform 3 := by
  intro e he
  simp only [blocks,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

theorem cover : Covers 2 blocks := by
  have test : ∀ x y : Fin 11,x≠y → ∃ b∈blocks,x∈b ∧ y∈b := by decide
  intro T sz
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp sz
  obtain ⟨b,h,hx,hy⟩ := test x y ne
  exact ⟨b,h,by simp [hx,hy]⟩

theorem lower (D : Family 11) (hu : D.IsUniform 3) (hc : Covers 2 D) : 19≤D.card := by
  have covered : (univ : Finset (Fin 11)).powersetCard 2⊆D.biUnion (fun b => b.powersetCard 2) := by
    intro e he
    have sz := (mem_powersetCard.mp he).2
    obtain ⟨b,hb,sub⟩ := hc e sz
    exact mem_biUnion.mpr ⟨b,hb,mem_powersetCard.mpr ⟨sub,sz⟩⟩
  have union : (D.biUnion (fun b => b.powersetCard 2)).card ≤ ∑ b∈D,(b.powersetCard 2).card := by
    exact?
  have total : (∑ b∈D,(b.powersetCard 2).card)=D.card*3 := by
    calc
      _=∑ _b∈D,3 := sum_congr rfl fun b hb => by rw [card_powersetCard,hu b hb] <;> decide
      _=_ := by simp
  have out := (card_le_card covered).trans union
  rw [total,card_powersetCard,card_univ,Fintype.card_fin,show (11:ℕ).choose 2=55 by decide] at out
  omega

/-- Exact value of the registered extremal number for 11 vertices, rank 8, forbidden order 9. -/
theorem exact_count : Hypergraph.cliqueExtremalNumber 11 8 9=146 := by
  have minimum := least_cover_size (n:=11) (k:=9) (r:=8) (by decide) (by decide)
  change IsLeast {a : ℕ | ∃ D : Family 11,D.IsUniform 3 ∧ Covers 2 D ∧ D.card=a}
    ((11:ℕ).choose 8-Hypergraph.cliqueExtremalNumber 11 8 9) at minimum
  obtain ⟨D,hu,hc,card⟩ := minimum.1
  have lo := lower D hu hc
  have hi := minimum.2 (show blocks.card∈{a : ℕ | ∃ D : Family 11,D.IsUniform 3 ∧ Covers 2 D ∧ D.card=a}
    from ⟨blocks,uniform,cover,rfl⟩)
  rw [size] at hi
  have ch : (11:ℕ).choose 8=165 := by decide
  omega

end FleetHelpers.ElevenRankEight
