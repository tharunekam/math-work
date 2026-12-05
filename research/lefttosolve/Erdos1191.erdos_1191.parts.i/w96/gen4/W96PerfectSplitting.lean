import W96QuarterOverlap
import W96DensePhases

/-! A perfect difference set simultaneously splits every listed infinite subset of a Sidon set. -/

namespace W96PerfectSplitting

open Set Filter W96QuarterArcs W96QuarterAvailability W96QuarterOverlap
open W96SparseEdits W96DensePhases
open scoped Topology

private theorem infinite_of_late {U : Set ℕ} (late : ∀ L : ℕ, ∃ x ∈ U, L < x) : U.Infinite := by
  intro fin
  obtain ⟨L,hL⟩ := fin.bddAbove
  obtain ⟨x,hx,far⟩ := late L
  exact (not_le_of_gt far) (hL hx)

private theorem remains_infinite {U V E : Set ℕ} {W : ℕ → ℕ}
    (cover : U ⊆ V ∪ E) (enough : ∀ x, W x ≤ count U x) (grows : Tendsto W atTop atTop)
    (small : Tendsto (fun x => (count E x : ℝ)/(W x : ℝ)) atTop (𝓝 0)) : V.Infinite := by
  intro fin
  have low := (Metric.tendsto_nhds.mp small) (1/2) (by norm_num)
  have high := (Filter.tendsto_atTop.mp grows) (2*V.ncard+2)
  obtain ⟨x,hl,hh⟩ := (low.and high).exists
  have sub : U ∩ Icc 1 x ⊆ V ∪ (E ∩ Icc 1 x) := by
    rintro z ⟨hz,hi⟩
    rcases cover hz with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,hi⟩
  have fe : (E ∩ Icc 1 x).Finite := (finite_Icc 1 x).subset inter_subset_right
  have hc : W x ≤ V.ncard+count E x :=
    (enough x).trans ((Set.ncard_le_ncard sub (fin.union fe)).trans (Set.ncard_union_le _ _))
  have hw : 0 < (W x : ℝ) := by exact_mod_cast (show 0 < W x by omega)
  rw [Real.dist_eq,sub_zero] at hl
  have hr := (div_lt_iff₀ hw).mp ((le_abs_self _).trans_lt hl)
  have h₁ : (W x : ℝ) ≤ (V.ncard : ℝ)+count E x := by exact_mod_cast hc
  have h₂ : 2*(V.ncard : ℝ)+2 ≤ (W x : ℝ) := by exact_mod_cast hh
  linarith

/-- There is a single perfect difference set with the exact prescribed
prefix containing and omitting infinitely many actual marks of every member
of a countable family of infinite subsets of the given infinite Sidon set. -/
theorem split_all_tests {S : Set ℕ} (hS : IsSidon S) (infiniteS : S.Infinite)
    (F : Finset ℕ) (hF : IsSidon (F : Set ℕ)) (B : ℕ) (bound : ∀ f ∈ F, f ≤ B)
    (P : ℕ → Set ℕ) (sub : ∀ i, P i ⊆ S) (infiniteP : ∀ i, (P i).Infinite) :
    ∃ A : Set ℕ, IsSidon A ∧ (∀ g : ℕ, 0 < g → ∃! a, a ∈ A ∧ a+g ∈ A) ∧
      (∀ z ≤ B, z ∈ A ↔ z ∈ F) ∧ ∀ i, (P i ∩ A).Infinite ∧ (P i ∖ A).Infinite := by
  let family : ℕ → Set ℕ := Nat.rec S (fun i _ => P i)
  have infFamily (i : ℕ) : (family i).Infinite := by
    cases i with
    | zero => exact infiniteS
    | succ i => exact infiniteP i
  obtain ⟨α,irr,hits,phase⟩ := exists_common_rotation family infFamily B
  let T := selected α S
  let Y (i : ℕ) := P i ∩ T
  let N (i : ℕ) := P i ∖ T
  have yes (i : ℕ) : (Y i).Infinite := by
    apply infinite_of_late
    intro L
    obtain ⟨x,hx,hl,k,hk⟩ := hits (i+1) 1 (1/4) (by norm_num) L
    have ho : nearParity α 1 x := ⟨k, by simpa only [Int.cast_one,sub_sub] using hk⟩
    exact ⟨x,⟨hx,sub i hx,ho⟩,hl⟩
  have no (i : ℕ) : (N i).Infinite := by
    apply infinite_of_late
    intro L
    obtain ⟨x,hx,hl,k,hk⟩ := hits (i+1) 0 (1/4) (by norm_num) L
    have hz : nearParity α 0 x := ⟨k,by simpa only [Int.cast_zero,add_zero,sub_zero] using hk⟩
    have outside : x ∉ T := fun h => distinct_sums hz hz hz h.2 (by decide) rfl
    exact ⟨x,⟨hx,outside⟩,hl⟩
  let W (i x : ℕ) := min (count (Y i) x) (count (N i) x)
  have grows (i : ℕ) : Tendsto (W i) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro q
    filter_upwards [(Filter.tendsto_atTop.mp (count_diverges (yes i))) q,
      (Filter.tendsto_atTop.mp (count_diverges (no i))) q] with x hy hn
    exact le_min hy hn
  obtain ⟨A,hs,hp,hseg,hEdit⟩ := perfect_negligible_edits F B hS hF bound
    (fun f hf => phase f (bound f hf)) irr (hits 0) W grows
  refine ⟨A,hs,hp,hseg,fun i => ?_⟩
  constructor
  · apply remains_infinite (U := Y i) (E := edits A T) _ (fun _ => min_le_left _ _) (grows i) (hEdit i)
    rintro x ⟨hx,ht⟩
    by_cases ha : x ∈ A
    · exact Or.inl ⟨hx,ha⟩
    · exact Or.inr (Or.inr ⟨ht,ha⟩)
  · apply remains_infinite (U := N i) (E := edits A T) _ (fun _ => min_le_right _ _) (grows i) (hEdit i)
    rintro x ⟨hx,ht⟩
    by_cases ha : x ∈ A
    · exact Or.inr (Or.inl ⟨ha,ht⟩)
    · exact Or.inl ⟨hx,ha⟩

end W96PerfectSplitting
