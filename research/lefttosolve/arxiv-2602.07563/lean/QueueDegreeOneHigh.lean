import QueueDegreeOneRows
import QueueDegreeOneEnergy

noncomputable section
namespace WastlundQueueDegreeOne
open WastlundQueueHarmonicEnergy

theorem early_force {x k H : ℝ} (hx : 1 ≤ x) (hk : 0 < k) (hxk : 2*x ≤ k)
    (hH : 1+(x-1)*((k-x)/(2*k)) ≤ H) : (2/k)/H ≤ 8/(x*k) := by
  have he : 1/4 ≤ (k-x)/(2*k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hh : x/4 ≤ H := by nlinarith only [hH,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx),hx]
  have hp : 0 < H := by linarith
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos hk hp) (mul_pos (by linarith) hk)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh hk.le]

theorem late_force {x k H : ℝ} (hx : 2 ≤ x) (hxk : x ≤ k) (hkx : k ≤ 2*x)
    (hH : 1+(x-1)*((k-x)/(2*k)) ≤ H) : (2/k)/H ≤ 16/(k*(k-x+1)) := by
  have kp : 0 < k := by linarith
  have he : k/4 ≤ x-1 := by linarith
  have hh : (k-x+1)/8 ≤ H := by
    have hmul := mul_le_mul_of_nonneg_right he (div_nonneg (sub_nonneg.mpr hxk) (by positivity : 0 ≤ 2*k))
    have hid : (k/4)*((k-x)/(2*k))=(k-x)/8 := by field_simp [kp.ne']; ring
    rw [hid] at hmul
    linarith
  have hp : 0 < H := by linarith
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos kp hp) (mul_pos kp (by linarith))).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh kp.le]

theorem early_steps {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : (k:ℝ) ≤ b) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (h0 : r 0=0) (rows : Rows m b k u r)
    (j : ℕ) (hj : 2*(j+1) ≤ k) : ‖delta r j‖ ≤ 24/(k:ℝ) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  induction j with
  | zero =>
    exact (first_step hk hm h0 rows).trans (div_le_div_of_nonneg_right (by norm_num) kr.le)
  | succ j ih =>
    let x : ℝ := (j:ℝ)+2
    have hx : 2 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hsmall : 2*x ≤ k := by dsimp [x]; exact_mod_cast (show 2*(j+2) ≤ k by omega)
    have hkx : x ≤ k := by linarith
    have hp : 0 < x := by linarith
    have hi := step_norm hk (kr.le.trans hb) hm hs hu (by omega : j+1 < k) rows
    change ‖delta r (j+1)‖ ≤ (1-1/(3*x))*‖delta r j‖+
      (2/(k:ℝ))/‖1+rowG m k b x u‖ at hi
    have force := early_force (by linarith : 1 ≤ x) kr hsmall
      (high_lower u kr hb (by linarith) hkx hm hu)
    have hcoef : 0 ≤ 1-1/(3*x) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have hprev := mul_le_mul_of_nonneg_left (ih (by omega)) hcoef
    have hid : (1-1/(3*x))*(24/(k:ℝ))+8/(x*k)=24/(k:ℝ) := by field_simp [hp.ne',kr.ne']; ring
    linarith only [hi,force,hprev,hid]

theorem high_steps {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : (k:ℝ) ≤ b) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (h0 : r 0=0) (rows : Rows m b k u r)
    (j : ℕ) (hj : j < k) : ‖delta r j‖ ≤ layer k (j+1) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have base (i : ℕ) : 24/(k:ℝ) ≤ layer k i := by
    apply div_le_div_of_nonneg_right _ kr.le
    linarith only [nonneg k (k-i)]
  induction j with
  | zero =>
    exact (first_step hk hm h0 rows).trans ((div_le_div_of_nonneg_right (by norm_num) kr.le).trans (base 1))
  | succ j ih =>
    by_cases he : 2*(j+2) ≤ k
    · exact (early_steps hk hb hm hs hu h0 rows (j+1) he).trans (base _)
    let x : ℝ := (j:ℝ)+2
    have hx : 2 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hkx : x ≤ k := by dsimp [x]; exact_mod_cast (show j+2 ≤ k by omega)
    have hlarge : (k:ℝ) ≤ 2*x := by dsimp [x]; exact_mod_cast (show k ≤ 2*(j+2) by omega)
    have ht := step_norm hk (kr.le.trans hb) hm hs hu hj rows
    change ‖delta r (j+1)‖ ≤ (1-1/(3*x))*‖delta r j‖+
      (2/(k:ℝ))/‖1+rowG m k b x u‖ at ht
    have hf := late_force hx hkx hlarge (high_lower u kr hb (by linarith) hkx hm hu)
    have heq : ((k-(j+1+1):ℕ):ℝ)+1=(k:ℝ)-x+1 := by
      rw [Nat.cast_sub (by omega : j+1+1 ≤ k)]
      dsimp [x]
      push_cast
      ring
    have hprev := ih (by omega)
    have hcoef : (1-1/(3*x))*‖delta r j‖ ≤ ‖delta r j‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (div_nonneg (by norm_num) (by linarith)))
    rw [layer_step hj,heq]
    linarith only [ht,hcoef,hf,hprev]

end WastlundQueueDegreeOne
