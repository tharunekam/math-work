import W390Sampling
import W390Removal

namespace W390

open Filter

/-- Samples on which inspection finds a forbidden induced four-set. -/
noncomputable def failingSamples {n : ℕ} (t : ℕ) (H : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard t).filter (fun T => ¬ goodOn H T)

theorem failingSamples_eq_badSamples {n : ℕ} (t : ℕ) {H : Finset (Finset (Fin n))}
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    failingSamples t H = W390Sampling.badSamples t (singleFour H) := by
  classical
  ext T
  simp only [failingSamples, W390Sampling.badSamples, Finset.mem_filter, bad_sample_iff hfree]

/-- A one-sided tester with bounded sample size has positive rejection probability on
inputs farther than the allowed edit budget from every good hypergraph. -/
def OneSidedTestable : Prop :=
  ∀ η : ℝ, 0 < η → ∃ t : ℕ, 4 ≤ t ∧ ∃ θ : ℝ, 0 < θ ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      H ⊆ Finset.univ.powersetCard 3 → ¬ H.ContainsCompleteHypergraph 3 4 →
      (∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
        goodOn G Finset.univ → η * (n.choose 3 : ℝ) < (editCost H G : ℝ)) →
      θ * (n.choose t : ℝ) ≤ ((failingSamples t H).card : ℝ)

/-- Quantitative finite transfer from a four-set count to the tester's sample count. -/
theorem failingSamples_lt_of_few {n t : ℕ} (ht : 4 ≤ t) (hn : t ≤ n)
    {H : Finset (Finset (Fin n))} (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    {θ : ℝ} (hθ : 0 < θ)
    (hsmall : ((singleFour H).card : ℝ) ≤
      θ / (2 * (t.choose 4 : ℝ)) * (n.choose 4 : ℝ)) :
    ((failingSamples t H).card : ℝ) < θ * (n.choose t : ℝ) := by
  have hX : (0 : ℝ) < (t.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hY : (0 : ℝ) < (n.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos (ht.trans hn)
  have hZ : (0 : ℝ) < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hB : singleFour H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 4 :=
    Finset.filter_subset _ _
  have hcount := W390Sampling.badSamples_sampling_bound ht (singleFour H) hB
  rw [← failingSamples_eq_badSamples t hfree] at hcount
  have hupper : ((failingSamples t H).card : ℝ) * (n.choose 4 : ℝ) ≤
      (θ / 2 * (n.choose t : ℝ)) * (n.choose 4 : ℝ) := by
    calc
      _ ≤ ((singleFour H).card : ℝ) * (t.choose 4 : ℝ) * (n.choose t : ℝ) := by
        exact_mod_cast hcount
      _ ≤ (θ / (2 * (t.choose 4 : ℝ)) * (n.choose 4 : ℝ)) *
          (t.choose 4 : ℝ) * (n.choose t : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hX.le) hZ.le
      _ = (θ / (2 * (t.choose 4 : ℝ)) * (t.choose 4 : ℝ)) *
          (n.choose t : ℝ) * (n.choose 4 : ℝ) := by ring
      _ = _ := by rw [← div_div, div_mul_cancel₀ _ hX.ne']
  by_contra! hlarge
  have hstrict := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (half_lt_self hθ) hZ) hY
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hlarge hY.le)) (hupper.trans_lt hstrict)

/-- Bounded one-sided testability implies the registered simultaneous induced-removal
statement, with threshold `θ / (2 * t.choose 4)` for the one-edge four-sets. -/
theorem removal_of_oneSidedTestable (htest : OneSidedTestable) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
      ¬ H.ContainsCompleteHypergraph 3 4 →
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 ∧
        ¬ G.ContainsCompleteHypergraph 3 4 ∧
        (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) ∧
        (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) ≤ η * (n.choose 3 : ℝ) := by
  classical
  intro η hη
  obtain ⟨t, ht, θ, hθ, htestn⟩ := htest η hη
  have hpos : (0 : ℝ) < (t.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos ht
  refine ⟨θ / (2 * (t.choose 4 : ℝ)), div_pos hθ (by positivity), ?_⟩
  filter_upwards [htestn, eventually_ge_atTop t] with n hn htn
  intro H hH hfree hsmall
  have hfew := failingSamples_lt_of_few ht htn hfree hθ hsmall
  by_contra hnone
  apply (not_le_of_gt hfew)
  apply hn H hH hfree
  intro G hG hgood
  apply lt_of_not_ge
  intro hle
  obtain ⟨hgfree, hsingle⟩ := (goodOn_univ_iff G).mp hgood
  apply hnone
  refine ⟨G, hG, hgfree, hsingle, ?_⟩
  simpa only [editCost, Nat.cast_add] using hle

end W390
