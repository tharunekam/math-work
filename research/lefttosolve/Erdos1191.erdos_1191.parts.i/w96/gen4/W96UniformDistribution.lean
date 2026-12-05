import W96QuarterOverlap

/-! The circle interval-frequency form of the analytic selection hypothesis. -/

namespace W96UniformDistribution

open Set Filter W96QuarterArcs W96QuarterAvailability W96QuarterOverlap W96SparseEdits
open scoped Topology

/-- In doubled phase coordinates the circle has circumference two. -/
def window (α c r : ℝ) : Set ℕ :=
  {x | ∃ k : ℤ, |2*α*(x : ℝ)-2*(k : ℝ)-c| < r}

/-- Uniform distribution along the positive marks of X, stated as the
frequency of every open arc of length less than the circumference. -/
def UniformPhases (α : ℝ) (X : Set ℕ) : Prop :=
  ∀ c r : ℝ, 0 < r → r < 1 →
    Tendsto (fun n => (count (X ∩ window α c r) n : ℝ)/(count X n : ℝ)) atTop (𝓝 r)

theorem selected_eq (α : ℝ) (S : Set ℕ) : selected α S = S ∩ window α 1 (1/4) := by
  ext x
  simp [selected, window, nearParity, sub_sub]

/-- Positive frequency for each arc yields arbitrarily late visits from the
source itself. This includes arcs crossing the zero phase. -/
theorem hits_of_uniform {α : ℝ} {S : Set ℕ} (hinf : S.Infinite) (uniform : UniformPhases α S) :
    Hits α S := by
  intro c ε hε L
  let r := min (ε/2) (1/2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hr₁ : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let U := S ∩ window α c r
  have visit : ∃ x ∈ U, L < x := by
    by_contra absent
    have bound (z : ℕ) (hz : z ∈ U) : z ≤ L := le_of_not_gt (fun h => absent ⟨z,hz,h⟩)
    have budget : ∀ᶠ x in atTop, |(count U x : ℝ)| ≤ (L : ℝ)+1 := by
      apply Filter.Eventually.of_forall
      intro x
      have cover : U ∩ Icc 1 x ⊆ ((Finset.range (L+1) : Finset ℕ) : Set ℕ) := by
        intro z hz
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bound z hz.1))
      have h := Set.ncard_le_ncard cover (Finset.range (L+1)).finite_toSet
      rw [Set.ncard_coe_finset,Finset.card_range] at h
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h
    have big : Tendsto (fun x => (count S x : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      obtain ⟨N,hN⟩ := exists_nat_ge b
      filter_upwards [(Filter.tendsto_atTop.mp (count_diverges hinf)) N] with x hx
      exact hN.trans (by exact_mod_cast hx)
    have hzero := bounded_edits_zero budget big
    have he : r = 0 := tendsto_nhds_unique (uniform c r hr hr₁) hzero
    exact hr.ne' he
  obtain ⟨x,⟨hx,k,hk⟩,hl⟩ := visit
  exact ⟨x,hx,hl,k,hk.trans hrε⟩

/-- With one irrational phase uniformly distributed along the source and
every listed infinite subset, one perfect set retains one quarter on all
these sets simultaneously and starts with exactly the prescribed marks. -/
theorem quarter_overlap_of_uniform {α : ℝ} {S : Set ℕ} (F : Finset ℕ) (B : ℕ)
    (hS : IsSidon S) (sourceInfinite : S.Infinite) (hF : IsSidon (F : Set ℕ))
    (bound : ∀ f ∈ F, f ≤ B) (phaseF : ∀ f ∈ F, nearParity α 0 f)
    (irr : Irrational α) (uniform : UniformPhases α S)
    (P : ℕ → Set ℕ) (sub : ∀ i, P i ⊆ S) (testInfinite : ∀ i, (P i).Infinite)
    (tests : ∀ i, UniformPhases α (P i)) :
    ∃ A : Set ℕ, IsSidon A ∧ (∀ g : ℕ, 0 < g → ∃! a, a ∈ A ∧ a+g ∈ A) ∧
      (∀ z ≤ B, z ∈ A ↔ z ∈ F) ∧
      Tendsto (fun x => (count A x : ℝ)/(count S x : ℝ)) atTop (𝓝 (1/4)) ∧
      Tendsto (fun x => (count (A ∩ S) x : ℝ)/(count S x : ℝ)) atTop (𝓝 (1/4)) ∧
      ∀ i, Tendsto (fun x => (count (A ∩ P i) x : ℝ)/(count (P i) x : ℝ)) atTop (𝓝 (1/4)) := by
  apply quarter_overlap F B hS hF bound phaseF irr (hits_of_uniform sourceInfinite uniform) P testInfinite
  · rw [selected_eq]
    exact uniform 1 (1/4) (by norm_num) (by norm_num)
  · intro i
    have eqset : selected α S ∩ P i = P i ∩ window α 1 (1/4) := by
      rw [selected_eq]
      ext x
      constructor
      · rintro ⟨⟨_,hw⟩,hp⟩
        exact ⟨hp,hw⟩
      · rintro ⟨hp,hw⟩
        exact ⟨⟨sub i hp,hw⟩,hp⟩
    rw [eqset]
    exact tests i 1 (1/4) (by norm_num) (by norm_num)

end W96UniformDistribution
