import DiscardedPrefixes

namespace Fleet687.Rosser

variable {ι : Type*}

theorem remaining_append (v : ι → ℝ) (xs ys : List ι) :
    remaining v (xs++ys) = remaining v xs*remaining v ys := by
  induction xs with
  | nil => simp [remaining]
  | cons x xs ih => simp [remaining,ih,mul_assoc]

theorem remaining_positive (v : ι → ℝ) (small : ∀ p, v p<1) (ps : List ι) :
    0 < remaining v ps := by
  induction ps with
  | nil => simp [remaining]
  | cons p rest ih => exact mul_pos (sub_pos.mpr (small p)) ih

theorem remaining_le_one (v : ι → ℝ) (valid : ∀ p, 0≤v p ∧ v p≤1) (ps : List ι) :
    remaining v ps ≤ 1 := by
  induction ps with
  | nil => simp [remaining]
  | cons p rest ih =>
    have down : 1-v p ≤ 1 := by linarith only [(valid p).1]
    exact (mul_le_mul_of_nonneg_right down
      (remaining_nonneg v (fun q => (valid q).2) rest)).trans (by simpa using ih)

def weightSum (v : ι → ℝ) : List ι → ℝ
  | [] => 0
  | p :: rest => v p + weightSum v rest

theorem union_bound (v : ι → ℝ) (valid : ∀ p, 0≤v p ∧ v p≤1) (ps : List ι) :
    1-weightSum v ps ≤ remaining v ps := by
  induction ps with
  | nil => simp [remaining,weightSum]
  | cons p rest ih =>
    simp only [remaining,weightSum]
    nlinarith only [ih, mul_nonneg (valid p).1 (sub_nonneg.mpr (remaining_le_one v valid rest))]

theorem normalize_cut (v : ι → ℝ) (small : ∀ p, v p<1) (chosen front tail : List ι) :
    (prefixProduct v chosen * remaining v tail) / remaining v (front++tail) =
      prefixProduct v chosen / remaining v front := by
  rw [remaining_append]
  field_simp [(remaining_positive v small front).ne', (remaining_positive v small tail).ne'] <;> ring

theorem prefix_inverse_bound (v : ι → ℝ) (valid : ∀ p, 0≤v p ∧ v p≤1)
    (front tail : List ι) {S : ℝ} (mass : weightSum v (front++tail)≤S) (small : S<1) :
    1/remaining v front ≤ 1/(1-S) := by
  have all : 1-S ≤ remaining v (front++tail) :=
    (sub_le_sub_left mass 1).trans (union_bound v valid (front++tail))
  rw [remaining_append] at all
  have part : remaining v front * remaining v tail ≤ remaining v front := by
    simpa using mul_le_mul_of_nonneg_left (remaining_le_one v valid tail)
      (remaining_nonneg v (fun q => (valid q).2) front)
  exact one_div_le_one_div_of_le (sub_pos.mpr small) (all.trans part)

end Fleet687.Rosser

#print axioms Fleet687.Rosser.remaining_positive
#print axioms Fleet687.Rosser.union_bound
#print axioms Fleet687.Rosser.normalize_cut
#print axioms Fleet687.Rosser.prefix_inverse_bound
