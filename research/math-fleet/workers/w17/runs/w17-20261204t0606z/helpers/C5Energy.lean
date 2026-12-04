import Mathlib

namespace MathFleetC5Energy

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def cross {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * g y else 0

noncomputable def onSet {V : Type} [DecidableEq V]
    (w : V → ℝ) (S : Finset V) : V → ℝ :=
  fun x => if x ∈ S then w x else 0

theorem cross_add_left {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g h : V → ℝ) :
    cross G (fun x => f x + g x) h = cross G f h + cross G g h := by
  have ht : ∀ x y : V,
      (if G.Adj x y then (f x + g x) * h y else 0) =
      (if G.Adj x y then f x * h y else 0) +
        (if G.Adj x y then g x * h y else 0) := by
    intro x y
    split_ifs <;> ring
  simp only [cross, ht, Finset.sum_add_distrib]

theorem cross_add_right {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g h : V → ℝ) :
    cross G f (fun x => g x + h x) = cross G f g + cross G f h := by
  have ht : ∀ x y : V,
      (if G.Adj x y then f x * (g y + h y) else 0) =
      (if G.Adj x y then f x * g y else 0) +
        (if G.Adj x y then f x * h y else 0) := by
    intro x y
    split_ifs <;> ring
  simp only [cross, ht, Finset.sum_add_distrib]

theorem cross_swap {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V → ℝ) : cross G f g = cross G g f := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxy : G.Adj x y
  · rw [if_pos hxy, if_pos hxy.symm, mul_comm]
  · rw [if_neg hxy, if_neg (fun h => hxy h.symm)]

theorem cross_onSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : V → ℝ) (S T : Finset V) :
    cross G (onSet f S) (onSet g T) =
      ∑ x ∈ S, f x * (∑ y ∈ T, if G.Adj x y then g y else 0) := by
  classical
  have hout : cross G (onSet f S) (onSet g T) =
      ∑ x ∈ S, ∑ y : V,
        if G.Adj x y then onSet f S x * onSet g T y else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x hx hxs
    apply Finset.sum_eq_zero
    intro y hy
    simp only [onSet, if_neg hxs, zero_mul, ite_self]
  rw [hout]
  apply Finset.sum_congr rfl
  intro x hx
  have hin : (∑ y : V, if G.Adj x y then onSet f S x * onSet g T y else 0) =
      ∑ y ∈ T, if G.Adj x y then onSet f S x * onSet g T y else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro y hy hyt
    simp only [onSet, if_neg hyt, mul_zero, ite_self]
  rw [hin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : G.Adj x y <;> simp [onSet, hx, hy, hxy]

theorem restricted_energy_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (F B : Finset V) (p : V) (r y τ z z_p : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ r)
    (hdis : ∀ x ∈ F, x ∉ B) (hpF : p ∉ F) (hpB : p ∉ B)
    (hind : ∀ x ∈ F, ∀ u ∈ F, ¬ G.Adj x u)
    (hmB : (∑ b ∈ B, w b) = z)
    (hBF : ∀ b ∈ B, (∑ x ∈ F, if G.Adj b x then w x else 0) ≤ τ)
    (hpFrow : (∑ x ∈ F, if G.Adj p x then w x else 0) ≤ y)
    (hpBrow : (∑ b ∈ B, if G.Adj p b then w b else 0) ≤ z_p) :
    (∑ x : V, ∑ u : V, if G.Adj x u then
      (if x ∈ F ∪ B then w x else if x = p then r else 0) *
      (if u ∈ F ∪ B then w u else if u = p then r else 0) else 0) ≤
      2 * r * y + 2 * τ * z + 2 * r * z_p + z ^ 2 := by
  classical
  let f := onSet w F
  let b := onSet w B
  let c := onSet (fun _ : V => r) ({p} : Finset V)
  have hsplit : (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0) =
      (fun x => (f x + b x) + c x) := by
    funext x
    by_cases hxF : x ∈ F
    · have hxB := hdis x hxF
      have hxp : x ≠ p := fun he => hpF (he ▸ hxF)
      simp [f, b, c, onSet, hxF, hxB, hxp]
    · by_cases hxB : x ∈ B
      · have hxp : x ≠ p := fun he => hpB (he ▸ hxB)
        simp [f, b, c, onSet, hxF, hxB, hxp]
      · by_cases hxp : x = p
        · subst x
          simp [f, b, c, onSet, hpF, hpB]
        · simp [f, b, c, onSet, hxF, hxB, hxp]
  have hff : cross G f f = 0 := by
    have he := cross_onSet G w w F F
    change cross G f f = _ at he
    rw [he]
    apply Finset.sum_eq_zero
    intro x hx
    have hi : (∑ u ∈ F, if G.Adj x u then w u else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [if_neg (hind x hx u hu)]
    rw [hi, mul_zero]
  have hbf : cross G b f ≤ z * τ := by
    have he := cross_onSet G w w B F
    change cross G b f = _ at he
    rw [he]
    calc
      _ ≤ ∑ i ∈ B, w i * τ := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (hBF i hi) (hw i))
      _ = z * τ := by rw [← Finset.sum_mul, hmB]
  have hbb : cross G b b ≤ z ^ 2 := by
    have he := cross_onSet G w w B B
    change cross G b b = _ at he
    rw [he]
    have hrow : ∀ i : V, (∑ u ∈ B, if G.Adj i u then w u else 0) ≤ z := by
      intro i
      rw [← hmB]
      apply Finset.sum_le_sum
      intro u hu
      by_cases h : G.Adj i u
      · simp [h]
      · simp [h, hw u]
    calc
      _ ≤ ∑ i ∈ B, w i * z := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hrow i) (hw i))
      _ = z ^ 2 := by rw [← Finset.sum_mul, hmB]; ring
  have hcf : cross G c f ≤ r * y := by
    have he := cross_onSet G (fun _ : V => r) w ({p} : Finset V) F
    change cross G c f = _ at he
    rw [he, Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_left hpFrow hr
  have hcb : cross G c b ≤ r * z_p := by
    have he := cross_onSet G (fun _ : V => r) w ({p} : Finset V) B
    change cross G c b = _ at he
    rw [he, Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_left hpBrow hr
  have hcc : cross G c c = 0 := by
    have he := cross_onSet G (fun _ : V => r) (fun _ : V => r)
      ({p} : Finset V) ({p} : Finset V)
    change cross G c c = _ at he
    rw [he]
    simp [G.loopless.irrefl]
  have hfb := cross_swap G f b
  have hfc := cross_swap G f c
  have hbc := cross_swap G b c
  change cross G
    (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0)
    (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0) ≤ _
  rw [hsplit]
  simp only [cross_add_left, cross_add_right]
  nlinarith only [hff, hbf, hbb, hcf, hcb, hcc, hfb, hfc, hbc]

end MathFleetC5Energy
