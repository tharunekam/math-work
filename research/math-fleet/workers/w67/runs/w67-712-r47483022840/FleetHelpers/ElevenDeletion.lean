import FleetHelpers.SmallOrders
import FleetHelpers.VertexLinks

namespace FleetHelpers.ElevenDeletion

open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Covers {n : ℕ} (R : Family n → Prop) (size : ℕ) : Prop :=
  ∀ H : Family n, H.IsUniform 3 → ¬ H.ContainsCompleteHypergraph 3 4 →
    H.card = size → R H

def Extends {n : ℕ} (R : Family n → Prop) (links : ℕ) (T : Family (n+1) → Prop) : Prop :=
  ∀ (H : Family (n+1)) (v : Fin (n+1)), H.IsUniform 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 → R (eraseVertex v H 3) →
    (edgeLink v H).card = links → T H

private theorem card_le_extremal {n : ℕ} (H : Family n)
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun e he ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu e he⟩, hf⟩


/-- A cardinality threshold and a smaller-order upper bound locate one labelled
deletion in a short interval, with its link size given by subtraction. -/
private theorem split_deletion {n size threshold upper : ℕ} (H : Family (n+1))
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4) (hc : H.card = size)
    (average : (n+1)*threshold < size*(n+1-3))
    (bound : Hypergraph.cliqueExtremalNumber n 3 4 ≤ upper) :
    ∃ v : Fin (n+1), threshold < (eraseVertex v H 3).card ∧
      (eraseVertex v H 3).card ≤ upper ∧
      (eraseVertex v H 3).card + (edgeLink v H).card = size := by
  obtain ⟨v,hv⟩ := exists_large_deletion H hu threshold (by simpa only [hc] using average)
  exact ⟨v,hv,(card_le_extremal _ (eraseVertex_uniform v H) (eraseVertex_free v H hf)).trans bound,
    (card_decomposition v H hu).trans hc⟩

theorem transfer {n small big links : ℕ} {A : Family n → Prop} {B : Family (n+1) → Prop}
    (base : Covers A small) (step : Extends A links B)
    (upper : Hypergraph.cliqueExtremalNumber n 3 4 ≤ small)
    (average : (n+1)*(small-1) < big*(n+1-3)) (diff : big = small+links) :
    Covers B big := by
  intro H hu hf hc
  obtain ⟨v,hv,hle,partition⟩ := split_deletion H hu hf hc average upper
  exact step H v hu hf (base _ (eraseVertex_uniform v H) (eraseVertex_free v H hf) (by omega))
    (by omega)

/-- Classify a 75-edge family by choosing a deletion of size either 53 or 54. -/
theorem cover_ten {A B : Family 9 → Prop} {C : Family 10 → Prop} (a : Covers A 53)
    (b : Covers B 54) (grow53 : Extends A 22 C) (grow54 : Extends B 21 C) : Covers C 75 := by
  intro H hu hf hc
  obtain ⟨v,hv,hle,partition⟩ := split_deletion (threshold := 52) H hu hf hc
    (by decide) SmallOrders.extremal_nine.le
  have hU := eraseVertex_uniform (r := 3) v H
  have hF := eraseVertex_free v H hf
  by_cases h53 : (eraseVertex v H 3).card = 53
  · exact grow53 H v hu hf (a _ hU hF h53) (by omega)
  · exact grow54 H v hu hf (b _ hU hF (by omega)) (by omega)

/-- Excluding a 28-edge link on every classified 75-edge ten-vertex family
rules out all eleven-vertex tetrahedron-free families above 102 edges. -/
theorem upper_eleven {C : Family 10 → Prop} (cover : Covers C 75)
    (ten : Hypergraph.cliqueExtremalNumber 10 3 4 ≤ 75)
    (no_link : Extends C 28 (fun _ => False)) : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102 := by
  have impossible : Covers (n := 11) (fun _ => False) 103 :=
    transfer cover no_link ten (by decide) (by decide)
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [Finset.mem_filter, Finset.mem_powerset] at hH
  obtain ⟨hsub,hf⟩ := hH
  by_contra! hlarge
  obtain ⟨J,hJ,hsize⟩ := Finset.exists_subset_card_eq (show 103 ≤ H.card by omega)
  have hU : J.IsUniform 3 := fun e he ↦ (Finset.mem_powersetCard.mp (hsub (hJ he))).2
  have hF : ¬ J.ContainsCompleteHypergraph 3 4 := by
    rintro ⟨S,hS,hcover⟩
    exact hf ⟨S,hS,fun e he ↦ hJ (hcover he)⟩
  exact impossible J hU hF hsize

end FleetHelpers.ElevenDeletion
