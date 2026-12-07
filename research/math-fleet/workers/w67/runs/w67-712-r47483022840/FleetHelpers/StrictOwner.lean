import Mathlib

namespace FleetHelpers.StrictOwner

noncomputable def incoming {ι : Type*} (s : Finset ι) (w b : ι → ℝ) (x : ℝ) : ℝ :=
  s.sum (fun i => w i * max (b i-x) 0)

noncomputable def varyingScore {ι : Type*} (s : Finset ι) (w b : ι → ℝ) (c x : ℝ) : ℝ :=
  c*x + 3*s.sum (fun i => w i * (max (b i-x) 0)^2)

theorem bump_equal {ι : Type*} (s : Finset ι) (w b : ι → ℝ) {x y : ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hxy : x ≤ y) (hz : incoming s w b x = 0) :
    varyingScore s w b 0 x = varyingScore s w b 0 y := by
  classical
  have hzero : ∀ i ∈ s, max (b i-x) 0 = 0 := by
    intro i hi
    have hn : ∀ j ∈ s, 0 ≤ w j * max (b j-x) 0 :=
      fun j hj => mul_nonneg (hw j hj).le (le_max_right _ _)
    have hle : w i * max (b i-x) 0 ≤ incoming s w b x := Finset.single_le_sum hn hi
    have hh : w i * max (b i-x) 0 = 0 := le_antisymm (by linarith) (hn i hi)
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt (hw i hi))
  have hs : s.sum (fun i => w i*(max (b i-x) 0)^2) =
      s.sum (fun i => w i*(max (b i-y) 0)^2) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hmx := hzero i hi
    have hx := le_max_left (b i-x) 0
    have hy : b i-y ≤ 0 := by linarith
    rw [hmx,max_eq_right hy]
  simp only [varyingScore,zero_mul,zero_add,hs]

theorem strict_incoming {ι : Type*} (s : Finset ι) (w b : ι → ℝ) {x c : ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hx : x ≤ 1) (stat : c = 6*incoming s w b x)
    (boundary : varyingScore s w b c x < varyingScore s w b c 1) :
    0 < incoming s w b x := by
  by_contra! hn
  have hnn : 0 ≤ incoming s w b x := Finset.sum_nonneg
    (fun i hi => mul_nonneg (hw i hi).le (le_max_right _ _))
  have hzero : incoming s w b x = 0 := le_antisymm hn hnn
  have hc : c = 0 := by linarith
  rw [hc] at boundary
  exact (ne_of_lt boundary) (bump_equal s w b hw hx hzero)

theorem actual_owner {ι : Type*} (s : Finset ι) (w b : ι → ℝ) (x : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : 0 < incoming s w b x) :
    ∃ i ∈ s, 0 < max (b i-x) 0 := by
  by_contra! hn
  have hsum : incoming s w b x ≤ 0 := Finset.sum_nonpos
    (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hn i hi))
  linarith

end FleetHelpers.StrictOwner
