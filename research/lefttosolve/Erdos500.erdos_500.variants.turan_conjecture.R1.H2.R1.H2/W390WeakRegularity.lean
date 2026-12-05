import W390Energy
import W390Iteration

namespace W390WeakRegularity

open W390Energy

variable {X : Type*} [Fintype X]

/-- Add one test with coefficient of magnitude `ε` and clip to the unit interval. -/
def Update (tests : Set (X → ℝ)) (ε : ℝ) (G G' : X → ℝ) : Prop :=
  ∃ T ∈ tests, ∃ s : ℝ, |s| = ε ∧ G' = fun x => clip (G x + s * T x)

/-- Any bounded signal has a bounded predictor with small residual correlation
against every test. The chain records its construction from the zero function. -/
theorem weak_regularity [Nonempty X] (F : X → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (tests : Set (X → ℝ)) (hT : ∀ T ∈ tests, ∀ x, |T x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (G : X → ℝ), k ≤ ⌊(1 : ℝ) / ε ^ 2⌋₊ ∧
      W390Iteration.Chain (Update tests ε) (fun A => ∀ x, |A x| ≤ 1) k (fun _ => 0) G ∧
      (∀ x, |G x| ≤ 1) ∧
      ∀ T ∈ tests, |correlation F G T| ≤ ε * (Fintype.card X : ℝ) := by
  classical
  let N : ℝ := Fintype.card X
  let I := fun G : X → ℝ => ∀ x, |G x| ≤ 1
  let good := fun G : X → ℝ => ∀ T ∈ tests, |correlation F G T| ≤ ε * N
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card X : ℝ)
    exact_mod_cast Fintype.card_pos
  have hc : 0 < ε ^ 2 * N := by positivity
  have hnonneg : ∀ G : X → ℝ, I G → 0 ≤ energy F G := by
    intro G _
    exact Finset.sum_nonneg fun x _ => sq_nonneg (F x - G x)
  have hdrop : ∀ G : X → ℝ, I G → ¬ good G →
      ∃ G', Update tests ε G G' ∧ I G' ∧ energy F G' + ε ^ 2 * N ≤ energy F G := by
    intro G _ hbad
    change ¬ ∀ T ∈ tests, |correlation F G T| ≤ ε * N at hbad
    push Not at hbad
    obtain ⟨T, hmem, hlarge⟩ := hbad
    obtain ⟨s, hs, hdecr⟩ := step_of_correlation F G T hε.le hF (hT T hmem) hlarge.le
    exact ⟨_, ⟨T, hmem, s, hs, rfl⟩, fun x => clip_bounded _, hdecr⟩
  have hstart : I (fun _ => 0) := by
    intro x
    norm_num
  obtain ⟨k, G, hk, hchain, hgood, hI⟩ :=
    W390Iteration.exists_good_of_energy (energy F) (Update tests ε) I good (ε ^ 2 * N)
      hc hnonneg hdrop (fun _ => 0) hstart
  have hzero : energy F (fun _ => 0) ≤ N := by
    simpa only [energy, sub_zero] using square_mass_le_card F hF
  have hratio : energy F (fun _ => 0) / (ε ^ 2 * N) ≤ (1 : ℝ) / ε ^ 2 := by
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ N := hzero
      _ = (1 : ℝ) / ε ^ 2 * (ε ^ 2 * N) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne'), one_mul]
  exact ⟨k, G, hk.trans (Nat.floor_mono hratio), hchain, hI, hgood⟩

end W390WeakRegularity
