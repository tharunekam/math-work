import UniformityLift
import Proofs.stepping_up_two_colourings

/-! Finite four-uniform Ramsey bound using Christian Lysenstøen's theorem
`stepping_up_two_colourings`, imported from his MIT-licensed repository
Chrislysen/stepping-up-ramsey at 0f1fbcd4d050b36e2c2f8cb361b121fbb159be7f.
The proof first lifts a graph coloring to triples by deleting the largest
vertex, then uses the same triple coloring for both inputs to that theorem. -/

namespace Erdos161Endpoint
open Finset

/-- Restrict a coloring along an injective map of vertex sets. -/
private theorem pull_noMono {V W C : Type*} (f : V ↪ W)
    {c : Finset W → C} {t k : ℕ} {i : C} (h : Solon.NoMono c t k i) :
    Solon.NoMono (fun e => c (e.map f)) t k i := by
  intro X hx
  obtain ⟨A,hA,ne⟩ := h (X.map f) (by simpa only [card_map] using hx)
  rw [powersetCard_map] at hA
  obtain ⟨e,he,rfl⟩ := mem_map.mp hA
  exact ⟨e,he,ne⟩

/-- A pair coloring on N vertices avoiding a monochromatic k-set gives a
4-uniform coloring on any n ≤ 2^N vertices avoiding a monochromatic
(2k+1)-set. Both colors use the same bound. -/
theorem four_from_pairs {N n k : ℕ} (hn : n ≤ 2^N) (hk : 1 ≤ k)
    (hp : Hypergraph.balancedColoringThreshold N 2 0 ≤ k) :
    Hypergraph.balancedColoringThreshold n 4 0 ≤ 2*k + 1 := by
  classical
  have h3 : Hypergraph.balancedColoringThreshold N 3 0 ≤ k+1 := by
    by_contra! fail
    have hr : RamseyOn N 3 (k+1) := (ramseyOn_iff_lt_threshold _ _ _).2 fail
    exact (not_lt_of_ge hp) ((ramseyOn_iff_lt_threshold _ _ _).1 (ramseyOn_descend (t:=2) 1 hr))
  obtain ⟨col,balanced⟩ := (threshold_zero_le_iff _ _ _).1 h3
  let χ (e : Finset (Fin N)) : Fin 2 := if col e then 1 else 0
  have h0 : Solon.NoMono χ 3 (k+1) 0 := by
    intro X hX
    obtain ⟨e,he,hcol⟩ := balanced X hX true
    exact ⟨e,he,by simp [χ,hcol]⟩
  have h1 : Solon.NoMono χ 3 (k+1) 1 := by
    intro X hX
    obtain ⟨e,he,hcol⟩ := balanced X hX false
    exact ⟨e,he,by simp [χ,hcol]⟩
  have htwo : 2 ≤ k+1 := by omega
  obtain ⟨ψ,ψ0,ψ1⟩ := stepping_up_two_colourings (k+1) (k+1) (k+1) (k+1)
    htwo htwo htwo htwo χ χ h0 h1 h0 h1
  have size : k+1+(k+1)-1 = 2*k+1 := by omega
  rw [size] at ψ0 ψ1
  let iso : Fin (2^N) ≃ (Fin N → Bool) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_fun])
  let f := (Fin.castLEEmb hn).trans iso.toEmbedding
  let c (e : Finset (Fin n)) := decide (ψ (e.map f) = 1)
  apply (threshold_zero_le_iff _ _ _).2
  refine ⟨c,?_⟩
  intro X hX b
  cases b with
  | false =>
    obtain ⟨e,he,hval⟩ := pull_noMono f ψ1 X hX
    exact ⟨e,he,by simpa [c] using hval⟩
  | true =>
    obtain ⟨e,he,hval⟩ := pull_noMono f ψ0 X hX
    have one : ψ (e.map f) = 1 := (su_fin2_cases _).resolve_left hval
    exact ⟨e,he,by simp [c,one]⟩

theorem four_le_twice_graph_add_one {n N : ℕ} (hn : n ≤ 2^N) :
    Hypergraph.balancedColoringThreshold n 4 0 ≤
      2 * Hypergraph.balancedColoringThreshold N 2 0 + 1 := by
  have zeroRamsey : RamseyOn N 2 0 := by
    intro c
    exact ⟨∅,by simp,false,by simp⟩
  have kpos := (ramseyOn_iff_lt_threshold _ _ _).1 zeroRamsey
  exact four_from_pairs hn kpos le_rfl

end Erdos161Endpoint

#print axioms Erdos161Endpoint.four_le_twice_graph_add_one
