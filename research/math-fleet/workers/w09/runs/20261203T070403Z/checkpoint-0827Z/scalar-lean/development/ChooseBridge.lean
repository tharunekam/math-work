import ScalarOrder

namespace MO121687.Scalar
open Finset

private theorem hockey (a k : ℕ) :
    ∑ j ∈ range a, j.choose k = a.choose (k+1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.choose_succ_succ']; omega

/-- A binomial coefficient of order k+2 is a positive linear combination of
integer calls, with explicit coefficients. -/
theorem choose_hinges (D a k : ℕ) (ha : a ≤ D) :
    ∑ j ∈ range D, j.choose k * (a - (j+1)) = a.choose (k+2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h (j : ℕ) : a+1-(j+1) = a-(j+1) + (if j<a then 1 else 0) := by
      split <;> omega
    simp_rw [h, Nat.mul_add, mul_ite, mul_one, mul_zero]
    rw [sum_add_distrib, ih (by omega)]
    have hcut : (∑ j ∈ range D, if j<a then j.choose k else 0) = ∑ j ∈ range a, j.choose k := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [hcut,hockey]
    exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ' a (k+1)).symm

/-- Difference of the two normalized expectations on natural-valued atoms. -/
noncomputable def gap (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  avg m (2*m) (fun k => f ((m+1)*k)) -
    (avg 1 m (fun k => f (2*k)) + avg 1 m (fun k => f (2*k+2*m)))/2

private theorem gap_congr {m : ℕ} {f g : ℕ → ℝ}
    (h : ∀ a, a ≤ (m+1)*(2*m) → f a = g a) (hm : 1 ≤ m) :
    gap m f = gap m g := by
  have hr : 4*m ≤ (m+1)*(2*m) := by nlinarith [Nat.mul_le_mul_left m hm]
  have h₁ : avg m (2*m) (fun k => f ((m+1)*k)) = avg m (2*m) (fun k => g ((m+1)*k)) :=
    avg_congr fun k hk => h _ (Nat.mul_le_mul_left _ hk)
  have h₂ : avg 1 m (fun k => f (2*k)) = avg 1 m (fun k => g (2*k)) :=
    avg_congr fun k hk => h _ (by omega)
  have h₃ : avg 1 m (fun k => f (2*k+2*m)) = avg 1 m (fun k => g (2*k+2*m)) :=
    avg_congr fun k hk => h _ (by omega)
  unfold gap
  rw [h₁,h₂,h₃]

private theorem gap_add (m : ℕ) (f g : ℕ → ℝ) :
    gap m (fun k => f k+g k) = gap m f+gap m g := by
  unfold gap
  simp only [avg_add]
  ring

private theorem gap_mul (m : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    gap m (fun k => c*f k) = c*gap m f := by
  unfold gap
  simp only [avg_mul]
  ring

private theorem gap_const (m : ℕ) (c : ℝ) : gap m (fun _ => c) = 0 := by
  simp only [gap, avg_const]
  ring

private theorem gap_sum (m D : ℕ) (F : ℕ → ℕ → ℝ) :
    gap m (fun k => ∑ j ∈ range D, F j k) = ∑ j ∈ range D, gap m (F j) := by
  induction D with
  | zero => simp [gap_const]
  | succ D ih => simp only [sum_range_succ, gap_add, ih]

private theorem call_cast (a s : ℕ) : call (a:ℝ) (s:ℝ) = ((a-s:ℕ):ℝ) := by
  rcases le_or_gt s a with h | h
  · rw [Nat.cast_sub h,call,max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,call,max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast h.le)

private theorem gap_call (m s : ℕ) :
    gap m (fun a => ((a-s:ℕ):ℝ)) = left m (s:ℝ)-right m (s:ℝ) := by
  simp only [gap,left,right,←call_cast, Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_two]

private theorem gap_id (m : ℕ) : gap m (fun a => (a:ℝ)) = 0 := by
  have h := gap_call m 0
  simp only [Nat.sub_zero,Nat.cast_zero,nonpos_strike m (t:=0) le_rfl,sub_self] at h
  exact h

private theorem gap_reflected_call {m : ℕ} (hm : 3 ≤ m) (s : ℕ) :
    0 ≤ gap m (fun a => ((((m+1)*(2*m)-a)-s:ℕ):ℝ)) := by
  set D := (m+1)*(2*m)
  set t := D-s
  have he : gap m (fun a => (((D-a)-s:ℕ):ℝ)) =
      gap m (fun a => (((a-t:ℕ):ℝ)) + ((t:ℝ)+(-1)*(a:ℝ))) := by
    apply gap_congr (hm := by omega)
    intro a ha
    have ht : D-a-s = t-a := by dsimp [t]; omega
    rw [ht]
    rcases le_total a t with h | h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
      ring
  rw [he, gap_add, gap_add, gap_const, gap_mul, gap_id,gap_call]
  have h := scalar_stop_loss hm (t:ℝ)
  linarith

/-- Comparison of every coefficient in the binomial basis, including reflection.
The first inequality uses the high exceptional coordinate, the second the low one. -/
theorem both_choose_gaps {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    0 ≤ gap m (fun a => (a.choose k : ℝ)) ∧
    0 ≤ gap m (fun a => (((m+1)*(2*m)-a).choose k : ℝ)) := by
  let D := (m+1)*(2*m)
  rcases k with _ | (_ | k)
  · simp [gap_const]
  · change 0 ≤ gap m (fun a => (a.choose 1 : ℝ)) ∧ 0 ≤ gap m (fun a => ((D-a).choose 1 : ℝ))
    simp only [Nat.choose_one_right, gap_id, le_refl, true_and]
    have he : gap m (fun a => ((D-a:ℕ):ℝ)) = gap m (fun a => (D:ℝ)+(-1)*(a:ℝ)) := by
      apply gap_congr (hm := by omega)
      intro a ha
      rw [Nat.cast_sub ha]
      ring
    change 0 ≤ gap m (fun a => ((D-a:ℕ):ℝ))
    rw [he, gap_add, gap_const, gap_mul, gap_id]
    norm_num
  · have aux (v : ℕ → ℕ) (hv : ∀ a, a ≤ D → v a ≤ D)
        (hc : ∀ j, j < D → 0 ≤ gap m (fun a => ((v a-(j+1):ℕ):ℝ))) :
        0 ≤ gap m (fun a => ((v a).choose (k+2) : ℝ)) := by
      have he : gap m (fun a => ((v a).choose (k+2) : ℝ)) =
          gap m (fun a => ∑ j ∈ range D, (j.choose k:ℝ)*((v a-(j+1):ℕ):ℝ)) := by
        apply gap_congr (hm := by omega)
        intro a ha
        exact_mod_cast (choose_hinges D (v a) k (hv a ha)).symm
      rw [he, gap_sum]
      apply sum_nonneg
      intro j hj
      rw [gap_mul]
      exact mul_nonneg (by positivity) (hc j (mem_range.mp hj))
    constructor
    · apply aux (fun a => a) (fun _ ha => ha)
      intro j _
      rw [gap_call]
      exact sub_nonneg.mpr (scalar_stop_loss hm _)
    · apply aux (fun a => D-a) (fun a _ => Nat.sub_le _ _)
      intro j hj
      exact gap_reflected_call hm _

#print axioms choose_hinges
#print axioms both_choose_gaps
end MO121687.Scalar
