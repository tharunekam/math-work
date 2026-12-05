import W251Relabel
import W251NormalForm
import W251FlagScores
import W251Density

/-! # From the six-vertex certificate to the restricted tetrahedron theorem -/

namespace W251Canonical

open Filter W251Order W251Sampling W251Symmetry W251Flags W251Encode W251Density W251ScoreExpectation

private theorem scoreOf_congr {a b : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ i j k, i < j → j < k → k < 6 → a i j k = b i j k) :
    scoreOf a = scoreOf b := by
  simp (disch := decide) only [scoreOf, rootType, extension, h]

private theorem sampled_edge_eq {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < 6) :
    sampleEdge (hostEdge H) (s ∘ σ) a b c =
      slotEdge (encode (pattern H s)) (orderList σ) a b c := by
  have ha : a < 6 := by omega
  have hb : b < 6 := by omega
  let i : Fin 6 := ⟨a,ha⟩
  let j : Fin 6 := ⟨b,hb⟩
  let k : Fin 6 := ⟨c,hc⟩
  have hij := σ.injective.ne (ne_of_lt (show i < j from hab))
  have hik := σ.injective.ne (ne_of_lt (show i < k from hab.trans hbc))
  have hjk := σ.injective.ne (ne_of_lt (show j < k from hbc))
  have hcard : ({σ i, σ j, σ k} : Finset (Fin 6)).card = 3 := by
    simp [hij, hik, hjk]
  unfold slotEdge
  rw [orderList_get σ a ha, orderList_get σ b hb, orderList_get σ c hc]
  rw [edge_encode (pattern H s) (σ i) (σ j) (σ k) hij hik hjk]
  simp only [sampleEdge, hostEdge, Function.comp_apply, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc, mem_pattern, hcard, true_and, Finset.image_insert, Finset.image_singleton]

theorem sample_score_eq_slot {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) :
    sampleScore (hostEdge H) (s ∘ σ) = slotScore (encode (pattern H s)) (orderList σ) :=
  scoreOf_congr (sampled_edge_eq H s σ)

/-- Relabel the sample to minimize its encoded mask, then apply the finite
certificate and sum over the bijection between the two permutation enumerators. -/
theorem certificate_nonnegative : W251Density.CertificateNonnegative := by
  classical
  intro n H hH ha s hs
  let c (σ : Equiv.Perm (Fin 6)) := encode (pattern H (s ∘ σ))
  obtain ⟨σ, _, minimal⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
  let u := s ∘ σ
  let m := encode (pattern H u)
  have hu : Function.Injective u := hs.comp σ.injective
  have hadm : W251Six.admissible m = true :=
    admissible_encode _ (pattern_subset H u) (pattern_avoids H u hu hH ha)
  have hmem : m ∈ W251Six.representatives := by
    apply W251NormalForm.mem_representatives (encode_lt _) hadm
    intro p hp
    obtain ⟨τ, rfl⟩ := exists_orderList hp
    rw [← W251Relabel.encode_relabel H u τ]
    exact minimal (τ.trans σ) (Finset.mem_univ _)
  have hsum : (∑ τ : Equiv.Perm (Fin 6), sampleScore (hostEdge H) (u ∘ τ)) = totalScore m := by
    calc
      _ = ∑ τ : Equiv.Perm (Fin 6), slotScore m (orderList τ) :=
        Finset.sum_congr rfl fun τ _ => sample_score_eq_slot H u τ
      _ = _ := sum_orderList (slotScore m)
  have hnonneg : (0 : ℤ) ≤ ∑ τ : Equiv.Perm (Fin 6), sampleScore (hostEdge H) (u ∘ τ) :=
    hsum.symm ▸ representative_score_nonneg hmem
  rw [← symmetrize_relabel (fun t => (sampleScore (hostEdge H) t : ℝ)) s σ]
  unfold symmetrize
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact_mod_cast hnonneg

/-- The restricted tetrahedron upper bound in the registered finite-hypergraph formulation. -/
theorem restricted_tetrahedron :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) :=
  W251Density.upper_of_certificate certificate_nonnegative

end W251Canonical
