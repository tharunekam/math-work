import QueueBinomialTranslation

noncomputable section
namespace WastlundQueueCenteredRow
open WastlundQueueBinomialTranslation

/-- Centering at the unique local equilibrium diagonalizes the same-row
operator. This identity also applies at the last death level in a row. -/
theorem centered (d : ℕ) (p g h : ℂ) (q old : Seq)
    (flow : ∀ j ≤ d+1, q j+g*((j:ℂ)*q j-p*lower q j) = old j-h*((j:ℂ)*old j)) :
    (1+((d:ℂ)+1)*g)*tr (-p) (d+1) q =
      (1-((d:ℂ)+1)*h)*tr (-p) (d+1) old-((d:ℂ)+1)*h*p*tr (-p) d old := by
  let n (f : Seq) : Seq := fun j => (j:ℂ)*f j
  have he := locality (-p) (d+1)
    (fun j => 1*q j+g*(1*n q j+(-p)*lower q j))
    (fun j => 1*old j+(-h)*n old j)
    (by intro j hj; simpa [n,sub_eq_add_neg] using flow j hj)
  rw [linear (-p) 1 g,linear (-p) 1 (-p),linear (-p) 1 (-h)] at he
  dsimp only [n] at he
  rw [index_succ,index_succ,lower_succ] at he
  linear_combination he

/-- The previous translated row remains controlled by increasing its base by
the distance between the two centers. -/
theorem change_center (d : ℕ) (p oldp : ℂ) (old : Seq) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j ≤ d, ‖tr (-oldp) j old‖ ≤ B^j) :
    ‖tr (-p) d old‖ ≤ (B+‖oldp-p‖)^d := by
  have H := norm_bound (oldp-p) d (fun j => tr (-oldp) j old) B 1 hB zero_le_one
    (by simpa using h)
  rw [combine] at H
  simpa only [show oldp-p+-oldp = -p by ring,one_mul] using H

theorem step_bound (d : ℕ) (T p s v : ℂ) (y g B : ℝ) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) (hB : 0 ≤ B) (hg : 0 ≤ g)
    (hT : ‖T‖*(1-y+y*g) ≤ 1) (hp : ‖p‖ ≤ g*B)
    (hs : ‖s‖ ≤ B^(d+1)) (hv : ‖v‖ ≤ B^d) :
    ‖T*(((1-y:ℝ):ℂ)*s-(y:ℂ)*p*v)‖ ≤ B^(d+1) := by
  have hx : ‖((1-y:ℝ):ℂ)*s-(y:ℂ)*p*v‖ ≤ (1-y+y*g)*B^(d+1) := by
    calc
      _ ≤ ‖((1-y:ℝ):ℂ)*s‖+‖(y:ℂ)*p*v‖ := norm_sub_le _ _
      _ ≤ (1-y)*B^(d+1)+y*(g*B)*B^d := by
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy,
          abs_of_nonneg (sub_nonneg.mpr hy1)]
        exact add_le_add (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hy1))
          (mul_le_mul (mul_le_mul_of_nonneg_left hp hy) hv (norm_nonneg _) (by positivity))
      _ = _ := by rw [pow_succ]; ring
  calc
    _ ≤ ‖T‖*((1-y+y*g)*B^(d+1)) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ B^(d+1) := by
      rw [←mul_assoc]
      exact mul_le_of_le_one_left (pow_nonneg hB _) hT

end WastlundQueueCenteredRow
