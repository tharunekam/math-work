import FleetHelpers.OddSimplexFaces
import FleetHelpers.CliqueFaces
import FleetHelpers.SubsetSampling

namespace FleetHelpers.OddSimplexAverage

open Finset FleetHelpers.CliqueSwaps FleetHelpers.CliqueDegrees FleetHelpers.OddSimplexFaces

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_faces (k : ℕ) (f : Finset V → ℕ) :
    (∑ Q ∈ (univ : Finset V).powersetCard (k+1), ∑ i ∈ Q, f (Q.erase i)) =
    (Fintype.card V-k) * ∑ P ∈ (univ : Finset V).powersetCard k, f P := by
  classical
  let U : Finset (Finset V) := univ
  have full (Q : Finset V) : Full U 0 Q := by intro e he; exact mem_univ _
  have allQ (j : ℕ) : cliques U 0 j = (univ : Finset V).powersetCard j := by
    ext Q
    simp [cliques, full Q]
  have add (P : Finset V) : yes U 0 P = Pᶜ := by
    ext i
    simp [yes, full (insert i P)]
  rw [← allQ (k+1), FleetHelpers.CliqueFaces.weighted_faces U 0 k f, allQ k, mul_sum]
  apply sum_congr rfl
  intro P h
  rw [add, card_compl, (mem_powersetCard.mp h).2]

theorem inside_eq (F : Finset (Finset V)) (r : ℕ) (uniform : ∀ e ∈ F, e.card=r) (Q : Finset V) :
    edgesOn F r Q = SubsetSampling.inside F Q := by
  ext e
  simp only [edgesOn, SubsetSampling.inside, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨sub, _⟩, edge⟩
    exact ⟨edge,sub⟩
  · rintro ⟨edge,sub⟩
    exact ⟨⟨sub,uniform e edge⟩,edge⟩

theorem aggregate (F : Finset (Finset V)) (r : ℕ) (odd : Odd r)
    (uniform : ∀ e ∈ F, e.card=r) (safe : ¬F.ContainsCompleteHypergraph r (r+1)) :
    2*(F.card*(Fintype.card V-r).choose 2) ≤
    (Fintype.card V).choose (r+2)*(r*(r+1)) +
    (Fintype.card V-(r+1)) * ∑ P ∈ (univ : Finset V).powersetCard (r+1),
      (edgesOn F r P).card*(r-(edgesOn F r P).card) := by
  classical
  let f := fun P : Finset V => (edgesOn F r P).card*(r-(edgesOn F r P).card)
  let samples := (univ : Finset V).powersetCard (r+2)
  have rows (Q : Finset V) (hQ : Q ∈ samples) :
      2*(edgesOn F r Q).card ≤ r*(r+1)+∑ i ∈ Q, f (Q.erase i) :=
    local_simplex F r odd safe Q (mem_powersetCard.mp hQ).2
  have bound := sum_le_sum rows
  rw [← mul_sum, sum_add_distrib] at bound
  have count : (∑ Q ∈ samples, (edgesOn F r Q).card) = F.card*(Fintype.card V-r).choose 2 := by
    simp_rw [inside_eq F r uniform]
    have a := SubsetSampling.incidence F r (r+2) (by omega) uniform
    simpa [samples] using a
  have aggregateFaces := sum_faces (r+1) f
  rw [count] at bound
  simpa only [samples, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, aggregateFaces] using bound

end FleetHelpers.OddSimplexAverage
