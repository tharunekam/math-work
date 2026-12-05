import W96QuarterAvailability
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-! Baire's theorem gives simultaneous dense phases on any countable list of infinite sets. -/

namespace W96DensePhases

open Set W96QuarterAvailability

private def test (S : Set ℕ) (c ε : ℝ) (L : ℕ) : Set ℝ :=
  {α | ∃ n ∈ S, L < n ∧ ∃ k : ℤ, |2*α*(n : ℝ)-2*(k : ℝ)-c| < ε}

private theorem test_open (S : Set ℕ) (c ε : ℝ) (L : ℕ) : IsOpen (test S c ε L) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro α ⟨n,hn,hL,k,hk⟩
  have f : Continuous (fun β : ℝ => |2*β*(n : ℝ)-2*(k : ℝ)-c|) := by fun_prop
  have localSet : IsOpen {β : ℝ | |2*β*(n : ℝ)-2*(k : ℝ)-c| < ε} :=
    isOpen_lt f continuous_const
  exact Filter.mem_of_superset (localSet.mem_nhds hk) (fun β hβ => ⟨n,hn,hL,k,hβ⟩)

private theorem test_dense {S : Set ℕ} (hS : S.Infinite) (c : ℝ) {ε : ℝ} (pos : 0 < ε)
    (L : ℕ) : Dense (test S c ε L) := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨M,hM⟩ := exists_nat_gt (1/r)
  have far : ∃ n ∈ S, max L M < n := by
    by_contra! h
    exact hS ((Set.finite_Iic (max L M)).subset (fun n hn => h n hn))
  obtain ⟨n,hn,hfar⟩ := far
  have hL := lt_of_le_of_lt (le_max_left L M) hfar
  have hM' := lt_of_le_of_lt (le_max_right L M) hfar
  have np : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le L).trans_lt hL
  have tight : 1 < (n : ℝ)*r :=
    (div_lt_iff₀ hr).mp (hM.trans (by exact_mod_cast hM'))
  let k : ℤ := ⌊x*(n : ℝ)-c/2⌋
  let y := ((k : ℝ)+c/2)/(n : ℝ)
  have bound₁ : (k : ℝ) ≤ x*n-c/2 := Int.floor_le _
  have bound₂ : x*n-c/2 < (k : ℝ)+1 := Int.lt_floor_add_one _
  have scaled : y*(n : ℝ) = (k : ℝ)+c/2 := div_mul_cancel₀ _ np.ne'
  have yx : y ≤ x := (div_le_iff₀ np).mpr (by linarith only [bound₁])
  have close : x-y < r := by
    by_contra! h
    have bad := mul_le_mul_of_nonneg_right h np.le
    linarith only [scaled,bound₂,tight,bad]
  refine ⟨y, ?_, n,hn,hL,k,?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr yx)]
    linarith
  · have he : 2*y*(n : ℝ)-2*(k : ℝ)-c = 0 := by linarith only [scaled]
    rwa [he, abs_zero]

private abbrev Index := ℚ ⊕ (ℕ × ℚ × ℕ × ℕ)

private def condition (S : ℕ → Set ℕ) : Index → Set ℝ
  | Sum.inl q => {(q : ℝ)}ᶜ
  | Sum.inr (i,q,j,L) => test (S i) q (1/((j : ℝ)+1)) L

/-- Every open interval contains irrational multipliers that hit all open
phase intervals arbitrarily late on every one of the prescribed sets. -/
theorem dense_simultaneous (S : ℕ → Set ℕ) (hS : ∀ i, (S i).Infinite) :
    Dense {α : ℝ | Irrational α ∧ ∀ i, Hits α (S i)} := by
  have ho : ∀ t, IsOpen (condition S t) := by
    rintro (q | ⟨i,q,j,L⟩)
    · exact isClosed_singleton.isOpen_compl
    · exact test_open _ _ _ _
  have hd : ∀ t, Dense (condition S t) := by
    rintro (q | ⟨i,q,j,L⟩)
    · exact dense_compl_singleton _
    · exact test_dense (hS i) _ (by positivity) _
  apply (dense_iInter_of_isOpen ho hd).mono
  intro α hα
  have all := Set.mem_iInter.mp hα
  refine ⟨?_,?_⟩
  · rintro ⟨q,rfl⟩
    exact (all (.inl q)) (Set.mem_singleton _)
  · intro i c ε hε L
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show c-ε/2 < c+ε/2 by linarith)
    obtain ⟨j,hj⟩ := exists_nat_gt (2/ε)
    have jp : 0 < (j : ℝ)+1 := by positivity
    have small : 1/((j : ℝ)+1) < ε/2 := by
      apply (div_lt_iff₀ jp).mpr
      have h := (div_lt_iff₀ hε).mp hj
      linarith
    obtain ⟨x,hx,hL,k,hk⟩ := all (.inr (i,q,j,L))
    refine ⟨x,hx,hL,k,abs_lt.mpr ?_⟩
    obtain ⟨hl,hr⟩ := abs_lt.mp hk
    constructor <;> linarith

/-- One multiplier simultaneously puts any prescribed bounded prefix in the
zero arc and visits every open interval on each infinite test set. -/
theorem exists_common_rotation (S : ℕ → Set ℕ) (hS : ∀ i, (S i).Infinite) (B : ℕ) :
    ∃ α : ℝ, Irrational α ∧ (∀ i, Hits α (S i)) ∧
      ∀ x : ℕ, x ≤ B → W96QuarterArcs.nearParity α 0 x := by
  let upper : ℝ := 1/(16*((B : ℝ)+1))
  have hupper : 0 < upper := by dsimp only [upper]; positivity
  obtain ⟨α,hI,hirr,hits⟩ := dense_iff_inter_open.mp (dense_simultaneous S hS)
    (Set.Ioo 0 upper) isOpen_Ioo (Set.nonempty_Ioo.mpr hupper)
  have hlo := hI.1
  have hbound : α*(16*((B : ℝ)+1)) < 1 :=
    (lt_div_iff₀ (show 0 < 16*((B : ℝ)+1) by positivity)).mp hI.2
  refine ⟨α,hirr,hits,?_⟩
  intro x hx
  refine ⟨0, ?_⟩
  simp only [Int.cast_zero, mul_zero, add_zero, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2*α*(x : ℝ))]
  have hxb : (x : ℝ) ≤ B+1 := by exact_mod_cast (hx.trans (Nat.le_succ _))
  have bound := mul_le_mul_of_nonneg_left hxb (show 0 ≤ 2*α by positivity)
  linarith only [bound,hbound]

end W96DensePhases
