import Mathlib

namespace MathFleet.W28.TwoPrimePeano

/-- A two-sided or one-sided Peano approximation on an arbitrary specified set. -/
def HasQuadraticApproximation (F : ℝ → ℝ) (x : ℝ) (A : Set ℝ) : Prop :=
  ∃ b c : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ A, |t-x| ≤ δ →
      |F t - (F x + b*(t-x) + c*(t-x)^2)| ≤ ε * |t-x|^2

private theorem chords_exclude (F : ℝ → ℝ) (x : ℝ) (A : Set ℝ)
    (chords : ∀ M : ℝ, 0<M → ∀ δ : ℝ, 0<δ →
      ∃ r u v : ℝ, 0<r ∧ r≤1 ∧ r≤δ ∧ u∈A ∧ v∈A ∧ |u-x|≤r ∧ |v-x|≤r ∧
        M*(|v-u|+r^2)<|F v-F u|) :
    ¬ HasQuadraticApproximation F x A := by
  rintro ⟨b,c,H⟩
  obtain ⟨δ,hδ,he⟩ := H 1 (by norm_num)
  let M := |b|+2*|c|+2
  have hM : 0<M := by dsimp [M]; positivity
  obtain ⟨r,u,v,hr,hr1,hrδ,hu,hv,hux,hvx,hchord⟩ := chords M hM δ hδ
  let Q := fun t : ℝ => F x + b*(t-x) + c*(t-x)^2
  have hres (t : ℝ) (ht : t∈A) (hrange : |t-x|≤r) : |F t-Q t|≤r^2 := by
    have hh := he t ht (le_trans hrange hrδ)
    have hp : |t-x|^2 ≤ r^2 := by gcongr
    dsimp [Q]
    linarith
  have hsum : |(v-x)+(u-x)|≤2 := by
    linarith [abs_add_le (v-x) (u-x)]
  have hcprod : |c*((v-x)+(u-x))| ≤ |c|*2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg c)
  have hcoef : |b+c*((v-x)+(u-x))|≤|b|+2*|c| := by
    linarith [abs_add_le b (c*((v-x)+(u-x)))]
  have hpoly : |Q v-Q u|≤(|b|+2*|c|)*|v-u| := by
    have hdiff : Q v-Q u=(b+c*((v-x)+(u-x)))*(v-u) := by dsimp [Q]; ring
    rw [hdiff,abs_mul]
    exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  have htriangle : |F v-F u|≤|F v-Q v|+|Q v-Q u|+|F u-Q u| := by
    have hh : F v-F u = (F v-Q v)+(Q v-Q u)-(F u-Q u) := by ring
    rw [hh]
    apply le_trans (show |(F v-Q v)+(Q v-Q u)-(F u-Q u)| ≤ |(F v-Q v)+(Q v-Q u)|+|F u-Q u| by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((F v-Q v)+(Q v-Q u)) (-(F u-Q u)))
    exact add_le_add_right (abs_add_le _ _) _
  have hbound : |F v-F u| ≤ (|b|+2*|c|)*|v-u|+2*r^2 := by
    linarith [hres v hv hvx,hres u hu hux]
  have ha : 0≤(|b|+2*|c|)*r^2 := by positivity
  have habs : 0≤|v-u| := abs_nonneg _
  dsimp [M] at hchord
  nlinarith only [hchord,hbound,ha,habs]

private theorem ideal_identity (x R p : ℝ) (hx : 0<x) (hR : x<R) (hp : R/(R-x)<p) :
    0 < R*(1-1/p)-x ∧
    R*(1-1/p)/(R*(1-1/p)-x) =
      R/(R-x)+(R/(R-x))*(R/(R-x)-1)/(p-R/(R-x)) := by
  have hd : 0<R-x := sub_pos.mpr hR
  have hT : 0<R/(R-x) := div_pos (lt_trans hx hR) hd
  have hp0 : 0<p := lt_trans hT hp
  have hcross : R < p*(R-x) := (div_lt_iff₀ hd).mp hp
  have he : R*(1-1/p)-x=(p*(R-x)-R)/p := by field_simp [ne_of_gt hp0] <;> ring
  have hnew : 0<R*(1-1/p)-x := by rw [he]; exact div_pos (sub_pos.mpr hcross) hp0
  refine ⟨hnew, ?_⟩
  have hpos : 0<p-R/(R-x) := sub_pos.mpr hp
  field_simp [ne_of_gt hp0,ne_of_gt hd,ne_of_gt hnew,ne_of_gt hpos,
    ne_of_gt (sub_pos.mpr hcross)] <;> ring

/-- The Euler insertion map and the analytic obstruction used on the common
left and right scales. The prime-gap existence theorem is separate. -/
theorem insertion_and_quadratic_obstruction :
    (∀ x R p : ℝ, 0<x → x<R → R/(R-x)<p →
      0<R*(1-1/p)-x ∧ R*(1-1/p)/(R*(1-1/p)-x) =
        R/(R-x)+(R/(R-x))*(R/(R-x)-1)/(p-R/(R-x))) ∧
    (∀ (F : ℝ → ℝ) (x : ℝ) (A : Set ℝ),
      (∀ M : ℝ, 0<M → ∀ δ : ℝ, 0<δ →
        ∃ r u v : ℝ, 0<r ∧ r≤1 ∧ r≤δ ∧ u∈A ∧ v∈A ∧ |u-x|≤r ∧ |v-x|≤r ∧
          M*(|v-u|+r^2)<|F v-F u|) → ¬ HasQuadraticApproximation F x A) :=
  ⟨ideal_identity, chords_exclude⟩

end MathFleet.W28.TwoPrimePeano
