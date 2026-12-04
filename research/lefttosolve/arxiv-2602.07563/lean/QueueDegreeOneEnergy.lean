import QueueHarmonicEnergy

noncomputable section
open scoped BigOperators
namespace WastlundQueueDegreeOne
open WastlundQueueHarmonicEnergy

theorem tail_first {k r : ℕ} (hr : r<k) :
    tail k r = 1/((r:ℝ)+1)+tail k (r+1) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge r k with h | h
    · rw [show tail (k+1) r=tail k r+1/((k:ℝ)+1) from if_pos hr,
        show tail (k+1) (r+1)=tail k (r+1)+1/((k:ℝ)+1) from if_pos (by omega), ih h]
      ring
    · have : r=k := by omega
      subst r
      rw [show tail (k+1) k=tail k k+1/((k:ℝ)+1) from if_pos hr,
        outside (le_rfl : k≤k),outside (le_rfl : k+1≤k+1)]
      ring

def layer (k j : ℕ) : ℝ := (60+16*tail k (k-j))/(k:ℝ)

theorem layer_step {k j : ℕ} (hj : j<k) :
    layer k (j+1)=layer k j+16/((k:ℝ)*((k-(j+1):ℕ)+1:ℝ)) := by
  have h : k-(j+1)+1=k-j := by omega
  have he := tail_first (k:=k) (r:=k-(j+1)) (by omega)
  rw [h] at he
  unfold layer
  rw [he]
  have hk : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have hd : (((k-(j+1):ℕ):ℝ)+1)≠0 := by positivity
  field_simp [hk,hd] <;> ring

theorem layer_nonneg (k j : ℕ) : 0≤layer k j :=
  div_nonneg (by linarith only [nonneg k (k-j)] : 0≤60+16*tail k (k-j)) (Nat.cast_nonneg k)

theorem layer_mono {k j : ℕ} (hj : j<k) : layer k j≤layer k (j+1) := by
  rw [layer_step hj]
  exact le_add_of_nonneg_right (by positivity)

theorem energy_from_steps {k : ℕ} (hk : 0<k) (r : ℕ→ℂ) (h0 : r 0=0)
    (hs : ∀ j<k, ‖r (j+1)-r j‖≤layer k (j+1)) :
    (∑ j ∈ Finset.range k, (max ‖r (j+1)-r j‖ (‖r (j+1)‖/(j+1:ℕ)))^2) ≤ 8000/(k:ℝ) := by
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have hmean (j : ℕ) (hj : j≤k) : ‖r j‖≤(j:ℝ)*layer k j := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have h := norm_add_le (r (j+1)-r j) (r j)
      rw [sub_add_cancel] at h
      have hm := mul_le_mul_of_nonneg_left (layer_mono (by omega : j<k)) (Nat.cast_nonneg j)
      push_cast
      nlinarith only [h,hs j (by omega),ih (by omega),hm]
  have hm (j : ℕ) (hj : j ∈ Finset.range k) :
      (max ‖r (j+1)-r j‖ (‖r (j+1)‖/(j+1:ℕ)))^2 ≤ (layer k (j+1))^2 := by
    have hi := Finset.mem_range.mp hj
    apply pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_left _ _)) _ 2
    apply max_le (hs j hi)
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hmean (j+1) (by omega)
  have er : (∑ j ∈ Finset.range k,(layer k (j+1))^2) =
      ∑ i ∈ Finset.range k, ((60+16*tail k i)/(k:ℝ))^2 := by
    apply Finset.sum_bij (fun j _ => k-(j+1))
    · intro j hj
      exact Finset.mem_range.mpr (by omega)
    · intro j hj i hi e
      simp only [Finset.mem_range] at hj hi
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact ⟨k-(i+1),Finset.mem_range.mpr (by omega),by omega⟩
    · intro j hj
      rfl
  have ex (i : ℕ) : ((60+16*tail k i)/(k:ℝ))^2 =
      ((3600+1920*tail k i)+256*(tail k i)^2)/(k:ℝ)^2 := by ring
  apply (Finset.sum_le_sum hm).trans
  rw [er]
  simp_rw [ex]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,sum_tail]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply (div_le_div_iff₀ (sq_pos_of_pos kp) kp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (square_sum_le k) kp.le, sq_nonneg (k:ℝ)]

end WastlundQueueDegreeOne
