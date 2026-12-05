import W160Mask

/-! Complementary sparse halves on finite simple graphs. The transfer and
fractional-coordinate induction below extend W17's bounded-capacity rounding
(blob ba940a1b1fcf43da8d2128813194490cc683868d) to a translated energy.
Centering at half of the capacity then gives the paired objective in the
registered Vega16 hypotheses. -/
namespace W160PairedRounding

open MathFleetFractionalRounding

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bounded_round_shifted {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w f offset : V → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ w x) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      (∑ x, g x) = (∑ x, f x) ∧ Q G (fun x => g x - offset x) ≤ Q G (fun x => f x - offset x) ∧
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ w x) →
      ∃ k : V → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ w x) ∧
        (∑ x, k x) = (∑ x, g x) ∧ Q G (fun x => k x - offset x) ≤ Q G (fun x => g x - offset x) ∧
        (Finset.univ.filter (fun x : V => 0 < k x ∧ k x < w x)).card ≤ 1 by
    exact h _ f (le_refl _) hf
  intro m
  induction m with
  | zero =>
    intro g hcard hg
    exact ⟨g, hg, rfl, le_refl _, by omega⟩
  | succ m ih =>
    intro g hcard hg
    let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
    by_cases hsmall : F.card ≤ 1
    · exact ⟨g, hg, rfl, le_refl _, hsmall⟩
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y - offset y else 0) ≤
              (∑ y : V, if G.Adj v y then g y - offset y else 0) := by
        rcases le_total
          (∑ y : V, if G.Adj a y then g y - offset y else 0)
          (∑ y : V, if G.Adj b y then g y - offset y else 0) with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (w u - g u) (g v)
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hv.1
      have ht : 0 ≤ t := le_of_lt ht_pos
      let g' : V → ℝ := fun x =>
        if x = u then g u + t else if x = v then g v - t else g x
      have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ w x := by
        intro x
        by_cases h1 : x = u
        · subst x
          simp only [g', ite_true]
          have hle : t ≤ w u - g u := min_le_left _ _
          constructor <;> linarith [(hg u).1, (hg u).2]
        · by_cases h2 : x = v
          · subst x
            simp only [g', if_neg h1, ite_true]
            have hle : t ≤ g v := min_le_right _ _
            constructor <;> linarith [(hg v).1, (hg v).2]
          · simp only [g', if_neg h1, if_neg h2]
            exact hg x
      have hsum : (∑ x : V, g' x) = (∑ x : V, g x) := by
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) =
              ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hquad : Q G (fun x => g' x - offset x) ≤ Q G (fun x => g x - offset x) := by
        have htranslate : (fun x => g' x - offset x) =
            (fun x => if x = u then (g u - offset u) + t else if x = v
              then (g v - offset v) - t else g x - offset x) := by
          funext x
          by_cases hu' : x = u
          · subst x
            simp only [g', if_pos rfl]
            ring
          · by_cases hv' : x = v
            · subst x
              simp only [g', if_neg hu', if_pos rfl]
              ring
            · simp only [g', if_neg hu', if_neg hv']
        rw [htranslate]
        exact quad_shift_le G (fun x => g x - offset x) u v huv t ht hdeg
      have hFsub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < w x) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst x
            exact huF
          · by_cases h2 : x = v
            · subst x
              exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (w u - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have hmem : u ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact huF
            have hlt := (Finset.mem_filter.mp hmem).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt
            linarith
          · have hmem : v ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact hvF
            have hgt := (Finset.mem_filter.mp hmem).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt
            linarith
      have hcard_lt : (Finset.univ.filter
          (fun x : V => 0 < g' x ∧ g' x < w x)).card < F.card :=
        Finset.card_lt_card hFsub
      dsimp only [F] at hcard_lt
      obtain ⟨k, hk, hksum, hkquad, hkcard⟩ := ih g' (by omega) hg'
      exact ⟨k, hk, hksum.trans hsum, le_trans hkquad hquad, hkcard⟩

private theorem centered_energy {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w s : V → ℝ) :
    Q G s + Q G (fun x => w x - s x) =
      2 * Q G (fun x => s x - w x / 2) + (1 / 2) * Q G w := by
  unfold Q
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : G.Adj x y <;> simp [h] <;> ring

/-- The combined energy of complementary halves has an extreme minimizer.
Starting from any feasible half, the returned mask and pivot preserve its mass
and decrease or preserve the sum of the two ordered edge energies. -/
theorem paired_half_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x) (hm : (∑ x, s x) = 1/2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ x ∈ I, w x) ≤ 1/2 ∧
      1/2 - (∑ x ∈ I, w x) ≤ w j ∧
      let t := fun x => if x ∈ I then w x else if x = j then 1/2 - ∑ z ∈ I, w z else 0
      Q G t + Q G (fun x => w x - t x) ≤ Q G s + Q G (fun x => w x - s x) := by
  obtain ⟨g,hg,hgm,he,hcard⟩ := bounded_round_shifted G w s (fun x => w x/2) hs
  obtain ⟨I,j,hj,hI,hcap,heq⟩ := one_partial_to_mask w g hg (hgm.trans hm) hcard
  refine ⟨I,j,hj,hI,hcap,?_⟩
  dsimp only
  rw [heq, centered_energy G w g, centered_energy G w s]
  linarith

end W160PairedRounding
