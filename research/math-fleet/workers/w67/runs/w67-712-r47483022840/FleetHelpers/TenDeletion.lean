import FleetHelpers.SmallOrders
import FleetHelpers.VertexLinks

namespace FleetHelpers.TenDeletion

open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

/-- Link sizes forced along the deletion chain 76, 54, 36, 23, 14
on ten through six vertices. -/
def requiredLinkSize : ℕ → ℕ
  | 6 => 9
  | 7 => 13
  | 8 => 18
  | 9 => 22
  | _ => 0

private abbrev Family (n : ℕ) := Finset (Finset (Fin n))

private def Classified (R : (n : ℕ) → Family n → Prop) (n size : ℕ) : Prop :=
  ∀ H : Family n, H.IsUniform 3 → ¬ H.ContainsCompleteHypergraph 3 4 →
    H.card = size → R n H

private theorem card_le_extremal {n : ℕ} (H : Family n)
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun e he ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu e he⟩, hf⟩

private theorem next_size {R : (n : ℕ) → Family n → Prop} {n small big : ℕ}
    (previous : Classified R n small)
    (step : ∀ (H : Family (n+1)) (v : Fin (n+1)), H.IsUniform 3 →
      ¬ H.ContainsCompleteHypergraph 3 4 → R n (eraseVertex v H 3) →
      (edgeLink v H).card = requiredLinkSize n → R (n+1) H)
    (upper : Hypergraph.cliqueExtremalNumber n 3 4 ≤ small)
    (average : (n+1) * (small-1) < big * (n+1-3))
    (difference : big = small + requiredLinkSize n) : Classified R (n+1) big := by
  intro H hu hf hcard
  obtain ⟨v, hv⟩ := exists_large_deletion H hu (small-1) (by simpa only [hcard] using average)
  have hU := eraseVertex_uniform (r := 3) v H
  have hF := eraseVertex_free v H hf
  have hle := (card_le_extremal (eraseVertex v H 3) hU hF).trans upper
  have hsize : (eraseVertex v H 3).card = small := by omega
  have hlinks := card_decomposition v H hu
  exact step H v hu hf (previous _ hU hF hsize) (by omega)

/-- A classification at the four smaller orders, together with its verified
one-vertex extension rule and exclusion at order ten, bounds every family.
Families larger than 76 are first thinned to exactly 76 edges. -/
theorem upper_of_registered_chain
    (R : (n : ℕ) → Finset (Finset (Fin n)) → Prop)
    (six : ∀ H : Finset (Finset (Fin 6)), H.IsUniform 3 →
      ¬ H.ContainsCompleteHypergraph 3 4 → H.card = 14 → R 6 H)
    (step : ∀ {n : ℕ} (H : Finset (Finset (Fin (n+1)))) (v : Fin (n+1)),
      H.IsUniform 3 → ¬ H.ContainsCompleteHypergraph 3 4 →
      R n (eraseVertex v H 3) → (edgeLink v H).card = requiredLinkSize n → R (n+1) H)
    (no_ten : ∀ H : Finset (Finset (Fin 10)), ¬ R 10 H) :
    Hypergraph.cliqueExtremalNumber 10 3 4 ≤ 75 := by
  have h7 : Classified R 7 23 :=
    next_size (n := 6) (small := 14) six step SmallOrders.extremal_six.le (by decide) (by decide)
  have h8 : Classified R 8 36 :=
    next_size (n := 7) (small := 23) h7 step SevenHypergraph.extremal_seven_le (by decide) (by decide)
  have h9 : Classified R 9 54 :=
    next_size (n := 8) (small := 36) h8 step SmallOrders.extremal_eight.le (by decide) (by decide)
  have h10 : Classified R 10 76 :=
    next_size (n := 9) (small := 54) h9 step SmallOrders.extremal_nine.le (by decide) (by decide)
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [Finset.mem_filter, Finset.mem_powerset] at hH
  obtain ⟨hsub, hf⟩ := hH
  by_contra! hlarge
  obtain ⟨J, hJ, hsize⟩ := Finset.exists_subset_card_eq (show 76 ≤ H.card by omega)
  have hU : J.IsUniform 3 := fun e he ↦ (Finset.mem_powersetCard.mp (hsub (hJ he))).2
  have hF : ¬ J.ContainsCompleteHypergraph 3 4 := by
    rintro ⟨S, hS, hcover⟩
    exact hf ⟨S, hS, fun e he ↦ hJ (hcover he)⟩
  exact no_ten J (h10 J hU hF hsize)

end FleetHelpers.TenDeletion
