import FluctuationDensity

/-! Split the variance of the ordered sum rows into a compulsory zero-gap
term and the variance of the nonzero differences. This is the finite
Erdős–Fuchs bound of Lev and Sárközy with its residual term retained. -/

noncomputable section

open Finset
open scoped Classical

namespace Erdos66Work

variable {G : Type*} [Fintype G] [AddCommGroup G]

private theorem sum_split_zero (f : G → ℝ) :
    ∑ x : G, f x = f 0 + ∑ x ∈ (univ : Finset G).erase 0, f x := by
  classical
  have h : insert (0 : G) ((univ : Finset G).erase 0) = univ := by simp
  calc
    _ = ∑ x ∈ insert (0 : G) ((univ : Finset G).erase 0), f x := by rw [h]
    _ = _ := Finset.sum_insert (by simp)

private theorem gap_total (a : G → ℝ) :
    ∑ h : G, gapWeight a h = (∑ x : G, a x)^2 := by
  classical
  have shifted (x : G) : (∑ h : G, a (x+h)) = ∑ h : G, a h := by
    let e : G ≃ G :=
      { toFun := fun h => x+h
        invFun := fun h => h-x
        left_inv := by
          intro h
          change x + h - x = h
          rw [add_comm x h, add_sub_cancel_right]
        right_inv := by
          intro h
          change x + (h - x) = h
          rw [add_comm x (h - x), sub_add_cancel] }
    exact Equiv.sum_comp e a
  calc
    _ = ∑ x : G, a x * ∑ h : G, a (x+h) := by
      simp only [gapWeight, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by simp only [shifted, ← Finset.sum_mul, pow_two]

/-- Exact finite variance formula. The two linear equations specify the
mean μ over all sum rows and the mean offAverage over nonzero gap rows. -/
theorem difference_variance_exact (a : G → ℝ) (μ offAverage : ℝ)
    (size : 1 < Fintype.card G)
    (mean : (Fintype.card G : ℝ) * μ = (∑ x : G, a x)^2)
    (offMean : ((Fintype.card G : ℝ)-1) * offAverage =
      (∑ x : G, a x)^2 - gapWeight a 0) :
    ∑ n : G, (sumWeight a n - μ)^2 =
      (Fintype.card G : ℝ) / ((Fintype.card G : ℝ)-1) * (gapWeight a 0 - μ)^2 +
      ∑ h ∈ (univ : Finset G).erase 0, (gapWeight a h - offAverage)^2 := by
  classical
  let s := (univ : Finset G).erase 0
  let v := (Fintype.card G : ℝ)
  have hv : (1 : ℝ) < v := by
    change (1 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast size
  have hv1 : v-1 ≠ 0 := by linarith
  have hcard : (s.card : ℝ) = v-1 := by
    have hi : insert (0 : G) s = univ := by simp [s]
    have h0 : (0 : G) ∉ s := by simp [s]
    have hn : s.card + 1 = Fintype.card G := by
      calc
        _ = (insert (0 : G) s).card := by simp [h0]
        _ = _ := by rw [hi, Finset.card_univ]
    have hr : (s.card : ℝ) + 1 = v := by
      change (s.card : ℝ) + 1 = (Fintype.card G : ℝ)
      exact_mod_cast hn
    linarith
  have split := sum_split_zero (gapWeight a)
  change _ = gapWeight a 0 + ∑ h ∈ s, gapWeight a h at split
  rw [gap_total] at split
  change v * μ = _ at mean
  change (v-1) * offAverage = _ at offMean
  have balanced : ∑ h ∈ s, (gapWeight a h - offAverage) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    linarith
  have shiftedEnergy :
      ∑ h ∈ s, (gapWeight a h - μ)^2 =
        (∑ h ∈ s, (gapWeight a h - offAverage)^2) + (v-1)*(offAverage-μ)^2 := by
    calc
      _ = ∑ h ∈ s, ((gapWeight a h - offAverage)^2 +
          (2*(offAverage-μ))*(gapWeight a h - offAverage) + (offAverage-μ)^2) := by
          apply Finset.sum_congr rfl
          intro h _
          ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          balanced, Finset.sum_const, nsmul_eq_mul, hcard]
        ring
  have hz : gapWeight a 0 - μ = -((v-1)*(offAverage-μ)) := by
    nlinarith only [mean, offMean]
  have baseline :
      (gapWeight a 0-μ)^2 + (v-1)*(offAverage-μ)^2 =
        v/(v-1)*(gapWeight a 0-μ)^2 := by
    rw [hz]
    field_simp [hv1] <;> ring
  rw [centered_sum_energy_eq_gap_energy, sum_split_zero]
  change (gapWeight a 0 - μ)^2 + (∑ h ∈ s, (gapWeight a h - μ)^2) =
    v/(v-1)*(gapWeight a 0 - μ)^2 + ∑ h ∈ s, (gapWeight a h - offAverage)^2
  rw [shiftedEnergy, ← baseline]
  ring

/-- Equality in the sharp finite bound holds exactly when all nonzero gaps
have the same weighted representation count. -/
theorem difference_variance_eq_iff (a : G → ℝ) (μ offAverage : ℝ)
    (size : 1 < Fintype.card G)
    (mean : (Fintype.card G : ℝ) * μ = (∑ x : G, a x)^2)
    (offMean : ((Fintype.card G : ℝ)-1) * offAverage =
      (∑ x : G, a x)^2 - gapWeight a 0) :
    (∑ n : G, (sumWeight a n - μ)^2 =
      (Fintype.card G : ℝ) / ((Fintype.card G : ℝ)-1) * (gapWeight a 0 - μ)^2) ↔
      ∀ h : G, h ≠ 0 → gapWeight a h = offAverage := by
  classical
  rw [difference_variance_exact a μ offAverage size mean offMean]
  constructor
  · intro heq h hh
    have hsum : ∑ k ∈ (univ : Finset G).erase 0, (gapWeight a k - offAverage)^2 = 0 := by
      linarith only [heq]
    have hmem : h ∈ (univ : Finset G).erase 0 := by simp [hh]
    have hle := Finset.single_le_sum (f := fun k : G => (gapWeight a k - offAverage)^2)
      (fun k _ => sq_nonneg _) hmem
    rw [hsum] at hle
    by_contra hn
    exact (not_lt_of_ge hle) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  · intro hall
    have hsum : ∑ k ∈ (univ : Finset G).erase 0, (gapWeight a k - offAverage)^2 = 0 := by
      apply Finset.sum_eq_zero
      intro h hm
      rw [hall h (Finset.mem_erase.mp hm).1]
      ring
    rw [hsum, add_zero]

/-- Indicator weights for an ordinary subset of a finite group. -/
def setWeight (A : Finset G) (x : G) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

omit [AddCommGroup G] in
private theorem setWeight_total (A : Finset G) :
    (∑ x : G, setWeight A x) = (A.card : ℝ) := by
  classical
  have hid : (univ : Finset G).filter (fun x => x ∈ A) = A := by ext x; simp
  calc
    _ = ∑ _x ∈ (univ : Finset G).filter (fun x => x ∈ A), (1 : ℝ) := by
      simp only [Finset.sum_filter, setWeight]
    _ = _ := by simp only [hid, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem setWeight_zero_gap (A : Finset G) :
    gapWeight (setWeight A) 0 = (A.card : ℝ) := by
  classical
  rw [← setWeight_total A]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A <;> simp [setWeight, hx]

/-- For a v-element group and a k-element subset the mean sum count is
k²/v and the mean nonzero gap count is k(k−1)/(v−1). -/
theorem set_difference_variance (A : Finset G) (size : 1 < Fintype.card G) :
    let v : ℝ := Fintype.card G
    let k : ℝ := A.card
    let μ := k^2/v
    let offAverage := k*(k-1)/(v-1)
    (∑ n : G, (sumWeight (setWeight A) n - μ)^2) =
      v/(v-1)*(k-μ)^2 +
      ∑ h ∈ (univ : Finset G).erase 0, (gapWeight (setWeight A) h - offAverage)^2 := by
  let v : ℝ := Fintype.card G
  let k : ℝ := A.card
  let μ := k^2/v
  let offAverage := k*(k-1)/(v-1)
  have hv : (1 : ℝ) < v := by
    change (1 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast size
  have hv0 : v ≠ 0 := by linarith
  have hv1 : v-1 ≠ 0 := by linarith
  have hm : v*μ = (∑ x : G, setWeight A x)^2 := by
    rw [setWeight_total]
    change v * (k^2/v) = k^2
    field_simp [hv0]
  have hl : (v-1)*offAverage = (∑ x : G, setWeight A x)^2 - gapWeight (setWeight A) 0 := by
    rw [setWeight_total, setWeight_zero_gap]
    change (v-1)*(k*(k-1)/(v-1)) = k^2-k
    field_simp [hv1] <;> ring
  have he := difference_variance_exact (setWeight A) μ offAverage size hm hl
  rw [setWeight_zero_gap] at he
  exact he

end Erdos66Work

#print axioms Erdos66Work.difference_variance_exact
#print axioms Erdos66Work.difference_variance_eq_iff
#print axioms Erdos66Work.set_difference_variance
