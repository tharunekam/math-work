import W34IntervalRoot

/-! # A counterexample sequence with convergent cubic density -/

open Filter Topology
open scoped Asymptotics

namespace W34DensityLimit

open W34B3 W34IntervalRoot

noncomputable def density (A : Finset ℕ) (N : ℕ) : ℝ := (A.card:ℝ)^3/(N:ℝ)

theorem finite_cubic_bound {N : ℕ} (hN : 0<N) {A : Finset ℕ}
    (hs : A ⊆ Finset.Icc 1 N) (hb : IsBh A 3) : A.card^3≤12*N := by
  have h := W34SignedSupport.elementary_card_bound hb hs
  by_cases hm : A.card≤1
  · by_cases h0 : A.card=0
    · simp [h0]
    · have h1 : A.card=1 := by omega
      rw [h1,one_pow]
      omega
  have hpair : A.card^2*(A.card-1)≤6*N := by omega
  have hdouble : A.card≤2*(A.card-1) := by omega
  calc
    A.card^3 = A.card^2*A.card := pow_succ _ _
    _ ≤ A.card^2*(2*(A.card-1)) := Nat.mul_le_mul_left _ hdouble
    _ = 2*(A.card^2*(A.card-1)) := by ring
    _ ≤ 12*N := by omega

theorem density_le_twelve {N : ℕ} (hN : 0<N) {A : Finset ℕ}
    (hs : A ⊆ Finset.Icc 1 N) (hb : IsBh A 3) : density A N≤12 := by
  unfold density
  apply (div_le_iff₀ (show (0:ℝ)<(N:ℝ) by exact_mod_cast hN)).mpr
  exact_mod_cast finite_cubic_bound hN hs hb

theorem unbounded_witnesses (h : ¬ UniformCubicUpper) :
    ∃ ε : ℝ, 0<ε ∧ ∀ L : ℕ, ∃ N : ℕ, L≤N ∧ ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N ∧ IsBh A 3 ∧ (1+ε)*(N:ℝ)<(A.card:ℝ)^3 := by
  classical
  by_contra! hn
  apply h
  intro ε he
  obtain ⟨L,hL⟩ := hn ε he
  apply Filter.eventually_atTop.mpr
  refine ⟨L,?_⟩
  intro N hN A hs hb
  exact hL N hN A hs hb

def LimitsAtMostOne : Prop :=
  ∀ (N : ℕ → ℕ) (A : ℕ → Finset ℕ) (z : ℝ), Tendsto N atTop atTop →
    (∀ i, A i ⊆ Finset.Icc 1 (N i)) → (∀ i, IsBh (A i) 3) →
    Tendsto (fun i => density (A i) (N i)) atTop (𝓝 z) → z≤1

theorem uniform_upper_of_limits (hlim : LimitsAtMostOne) : UniformCubicUpper := by
  classical
  by_contra hu
  obtain ⟨ε,he,h⟩ := unbounded_witnesses hu
  choose N hN A hs hb hv using (fun i : ℕ => h (i+1))
  have hpos (i : ℕ) : 0<N i := by have := hN i; omega
  have htop : Tendsto N atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro n
    filter_upwards [Filter.eventually_ge_atTop n] with i hi
    have := hN i
    omega
  let v := fun i : ℕ => density (A i) (N i)
  have hr (i : ℕ) : v i ∈ Set.Icc (1+ε) 12 := by
    refine ⟨?_,density_le_twelve (hpos i) (hs i) (hb i)⟩
    change 1+ε≤((A i).card:ℝ)^3/(N i:ℝ)
    apply (le_div_iff₀ (show (0:ℝ)<(N i:ℝ) by exact_mod_cast hpos i)).mpr
    exact (hv i).le
  obtain ⟨z,hz,φ,hφ,hzlim⟩ := isCompact_Icc.tendsto_subseq hr
  have hle := hlim (N ∘ φ) (A ∘ φ) z (htop.comp hφ.tendsto_atTop)
    (fun i => hs (φ i)) (fun i => hb (φ i)) hzlim
  linarith [hz.1]

theorem limits_of_uniform_upper (hu : UniformCubicUpper) : LimitsAtMostOne := by
  intro N A z ht hs hb hv
  by_contra! hz
  let ε := (z-1)/2
  have he : 0<ε := by dsimp [ε]; linarith
  have hr : 1+ε<z := by dsimp [ε]; linarith
  have hlow := hv.eventually (eventually_gt_nhds hr)
  have hn := ht.eventually (Filter.eventually_ge_atTop 1)
  have hhi := ht.eventually (hu ε he)
  have hfalse : ∀ᶠ i : ℕ in atTop, False := by
    filter_upwards [hlow,hn,hhi] with i hi hpos hcap
    have h := hcap (A i) (hs i) (hb i)
    have hbnd : density (A i) (N i)≤1+ε := by
      apply (div_le_iff₀ (show (0:ℝ)<(N i:ℝ) by exact_mod_cast (show 0<N i by omega))).mpr
      exact h
    exact (not_lt_of_ge hbnd) hi
  obtain ⟨_,hf⟩ := hfalse.exists
  exact hf

theorem uniform_upper_iff_limits : UniformCubicUpper ↔ LimitsAtMostOne :=
  ⟨limits_of_uniform_upper,uniform_upper_of_limits⟩

end W34DensityLimit
