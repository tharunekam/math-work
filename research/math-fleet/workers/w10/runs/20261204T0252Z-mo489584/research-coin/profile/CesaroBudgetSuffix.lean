/- Append after ConditionalClassification, CesaroDistance, and FiniteBudget.
The cardinalities, coin membership, and uniqueness below use original payments. -/

namespace OMA.CoinCesaroBudget489584

open Filter Topology OMA.S_mo_489584 OMA.CoinMaximum489584
open OMA.CoinCesaro489584 OMA.CoinFiniteBudget489584

noncomputable section

def occupancy (R : ℕ → Multiset ℕ) (s n : ℕ) : ℝ := if s ∈ R n then 1 else 0

def realRank (R : ℕ → Multiset ℕ) (n : ℕ) : ℝ := (R n).card

/-- The positive increment is exactly the event that the appended coin occurs
in the new unique optimum. -/
theorem absolute_rank_change {S : Set ℕ} (hu : UniqueSSR S) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (s : ℕ) (hs : s ∈ S) (n : ℕ) :
    |realRank R n-realRank R (n+s)| =
      2*occupancy R s (n+s) - (realRank R (n+s)-realRank R n) := by
  let T := s ::ₘ R n
  have hT : IsRep S (n+s) T := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | hm
      · exact hs
      · exact (hR n).1.1 a hm
    · change (s ::ₘ R n).sum = n+s
      rw [Multiset.sum_cons, (hR n).1.2, Nat.add_comm]
  have hupper : (R (n+s)).card ≤ (R n).card+1 := by
    simpa only [T, Multiset.card_cons] using (hR _).2 T hT
  by_cases hhit : s ∈ R (n+s)
  · obtain ⟨U, hU⟩ := Multiset.exists_cons_of_mem hhit
    have hsum := (hR (n+s)).1.2
    rw [hU, Multiset.sum_cons] at hsum
    have hrep : IsRep S n U := by
      refine ⟨?_, by omega⟩
      intro a ha
      apply (hR (n+s)).1.1
      rw [hU]
      exact Multiset.mem_cons.mpr (Or.inr ha)
    have hmin := (hR n).2 U hrep
    have hcard : (R (n+s)).card = U.card+1 := by rw [hU, Multiset.card_cons]
    have he : (R (n+s)).card = (R n).card+1 := by omega
    have hreal : realRank R (n+s) = realRank R n+1 := by
      unfold realRank
      exact_mod_cast he
    rw [hreal, occupancy, if_pos hhit, abs_of_nonpos (by linarith)]
    ring
  · have hlow : (R (n+s)).card ≤ (R n).card := by
      by_contra! hgt
      have hcard : T.card = (R (n+s)).card := by
        change (s ::ₘ R n).card = _
        rw [Multiset.card_cons]
        omega
      have hshort : IsShortest S (n+s) T := ⟨hT, fun V hV => hcard.trans_le ((hR _).2 V hV)⟩
      have heq := shortest_unique hu hshort (hR _)
      apply hhit
      rw [← heq]
      exact Multiset.mem_cons_self _ _
    have hr : realRank R (n+s) ≤ realRank R n := by
      unfold realRank
      exact_mod_cast hlow
    rw [occupancy, if_neg hhit, abs_of_nonneg (by linarith)]
    ring

private theorem average_change_identity {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n)) (s : ℕ) (hs : s ∈ S) (N : ℕ) :
    averagedDistance (realRank R) N 0 s =
      2*average (fun n => occupancy R s (n+s)) N -
        (average (fun n => realRank R (n+s)) N - average (realRank R) N) := by
  have hsum : (∑ n ∈ Finset.range N, |realRank R n-realRank R (n+s)|) =
      ∑ n ∈ Finset.range N, (2*occupancy R s (n+s)-(realRank R (n+s)-realRank R n)) :=
    Finset.sum_congr rfl (fun n _ => absolute_rank_change hu R hR s hs n)
  unfold averagedDistance average
  simp only [Nat.add_zero]
  rw [hsum]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem finite_occupancy_bound (R : ℕ → Multiset ℕ) (K : ℕ)
    (hK : ∀ n, (R n).card ≤ K) (T : Finset ℕ) (N : ℕ) :
    ∑ s ∈ T, 2*average (occupancy R s) N ≤ 2*(K:ℝ) := by
  classical
  by_cases hz : N = 0
  · subst N
    simp [average] <;> positivity
  have hp : 0 < (N:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have htotal : (∑ n ∈ Finset.range N, ∑ s ∈ T, occupancy R s n) ≤ (N:ℝ)*K := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, (K:ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        exact (sum_membership_le_card T (R n)).trans (by exact_mod_cast hK n)
      _ = _ := by simp [nsmul_eq_mul]
  have hfrac : (∑ n ∈ Finset.range N, ∑ s ∈ T, occupancy R s n)/(N:ℝ) ≤ K := by
    apply (div_le_iff₀ hp).mpr
    simpa only [mul_comm (K:ℝ) (N:ℝ)] using htotal
  unfold average
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm]
  linarith

/-- Finite total distance budget for denominations along the same extracted
Cesàro subsequence used for the additive distance. -/
theorem finite_distance_budget {S : Set ℕ} (hu : UniqueSSR S) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsShortest S n (R n)) (K : ℕ) (hK : ∀ n, (R n).card ≤ K)
    (d : ℕ × ℕ → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun n => averagedDistance (realRank R) (φ n) i j)
      atTop (𝓝 (d (i,j)))) (T : Finset ℕ) (hT : ∀ s ∈ T, s ∈ S) :
    ∑ s ∈ T, d (0,s) ≤ 2*(K:ℝ) := by
  classical
  have hphi : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hrank (n : ℕ) : 0 ≤ realRank R n ∧ realRank R n ≤ (K:ℝ) := by
    unfold realRank
    exact ⟨by positivity, by exact_mod_cast hK n⟩
  have hsingle (s : ℕ) (hs : s ∈ S) :
      Tendsto (fun j => 2*average (occupancy R s) (φ j)) atTop (𝓝 (d (0,s))) := by
    have hocc (n : ℕ) : 0 ≤ occupancy R s n ∧ occupancy R s n ≤ 1 := by
      by_cases hm : s ∈ R n <;> simp [occupancy, hm]
    have hdR := (average_shift_difference_tendsto_zero (realRank R) K hrank s).comp hphi
    have hdO := (average_shift_difference_tendsto_zero (occupancy R s) 1 hocc s).comp hphi
    have hexpr : Tendsto (fun j => averagedDistance (realRank R) (φ j) 0 s +
        (average (fun n => realRank R (n+s)) (φ j)-average (realRank R) (φ j)) -
        2*(average (fun n => occupancy R s (n+s)) (φ j)-average (occupancy R s) (φ j)))
        atTop (𝓝 (d (0,s))) := by
      simpa [Function.comp_def] using ((hlim 0 s).add hdR).sub (hdO.const_mul 2)
    apply hexpr.congr'
    filter_upwards with j
    rw [average_change_identity hu R hR s hs]
    ring
  have hsum : Tendsto (fun j => ∑ s ∈ T, 2*average (occupancy R s) (φ j))
      atTop (𝓝 (∑ s ∈ T, d (0,s))) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have hs := hsingle a (hT a (Finset.mem_insert_self _ _))
      have hrest := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
      simpa only [Finset.sum_insert ha] using hs.add hrest
  exact le_of_tendsto_of_tendsto' hsum tendsto_const_nhds
    (fun j => finite_occupancy_bound R K hK T (φ j))

theorem denomination_distance_tends_to_zero {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) (d : ℕ × ℕ → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ i j, Tendsto (fun n => averagedDistance (realRank R) (φ n) i j)
      atTop (𝓝 (d (i,j)))) :
    ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → d (0,s) < e :=
  tail_small_of_finite_budget S (fun s => d (0,s)) (2*(K:ℝ))
    (finite_distance_budget hu R hR K hK d φ hφ hlim)

end
end OMA.CoinCesaroBudget489584

#print axioms OMA.CoinCesaroBudget489584.absolute_rank_change
#print axioms OMA.CoinCesaroBudget489584.finite_distance_budget
#print axioms OMA.CoinCesaroBudget489584.denomination_distance_tends_to_zero
