import Mathlib

namespace FleetHelpers.SingletonSeparation

theorem cheap_owner_gap (p q r s : ℝ) (hp : 0 ≤ p) (hq : q ≤ p)
    (hr : 4*r < 3*p) (hs : 4*s < 3*q)
    (cover : 16*p ≤ 9*q ∨ 16*q ≤ 9*p ∨ 4*q ≤ 3*r ∨ 4*p ≤ 3*s) :
    16*q ≤ 9*p := by
  rcases cover with h | h | h | h <;> linarith

inductive GapChain : ℝ → ℝ → ℝ → Prop where
  | nil : GapChain 0 0 0
  | cons {q s e : ℝ} (p : ℝ) (previous : GapChain q s e)
      (hq : 0 ≤ q) (hp : 0 ≤ p) (separate : 16*q ≤ 9*p) :
      GapChain p (p+s) (p^2+e)

theorem chain_moments {p s e : ℝ} (h : GapChain p s e) :
    7*s ≤ 16*p ∧ 175*e ≤ 256*p^2 := by
  induction h with
  | nil => norm_num
  | cons p prev hq hp sep ih =>
    have hh := mul_self_le_mul_self (by positivity) sep
    rcases ih with ⟨h1,h2⟩
    constructor <;> nlinarith

theorem orthogonal_budget {ι : Type*} (t : Finset ι) (w c : ι → ℝ) (d : ℝ)
    (hw : ∀ i ∈ t, 0 < w i)
    (psd : ∀ x : ι → ℝ, 0 ≤ d + 2*(∑ i ∈ t, c i*x i) + ∑ i ∈ t, w i*(x i)^2) :
    (∑ i ∈ t, (c i)^2/w i) ≤ d := by
  have h := psd (fun i => -(c i)/w i)
  have hid : 2*(∑ i ∈ t, c i*(-(c i)/w i)) +
      (∑ i ∈ t, w i*(-(c i)/w i)^2) = -(∑ i ∈ t, (c i)^2/w i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [ne_of_gt (hw i hi)] <;> ring
  linarith

theorem signature_partition_error (d gap err : ℝ) (hd : 0 ≤ d)
    (psd : ∀ x y : ℝ, 0 ≤ 6*d*x^2 + 16*err*x*y + 16*gap*y^2) :
    0 ≤ gap ∧ 2*err^2 ≤ 3*d*gap := by
  constructor
  · have h := psd 0 1
    nlinarith
  · by_cases hp : 0 < d
    · have h := psd (-(8*err)) (6*d)
      by_contra! bad
      nlinarith [mul_pos hp (sub_pos.mpr bad)]
    · have heq : d=0 := le_antisymm (le_of_not_gt hp) hd
      subst d
      have h := psd (-(gap+1)) err
      nlinarith

end FleetHelpers.SingletonSeparation
