import QueueDegreeOneCoefficients

noncomputable section
namespace WastlundQueueDegreeOne

def Rows (m b : ℝ) (k : ℕ) (u : ℂ) (r : ℕ→ℂ) : Prop :=
  ∀ j < k, (1+rowG m k b ((j:ℝ)+1) u)*r (j+1)=
    rowG m k b ((j:ℝ)+1) u*r j+(drive m k ((j:ℝ)+1):ℂ)

def delta (r : ℕ→ℂ) (j : ℕ) := r (j+1)-r j

theorem first_step {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hm : 30*(k:ℝ) ≤ m) (h0 : r 0=0) (rows : Rows m b k u r) :
    ‖delta r 0‖ ≤ 2/(k:ℝ) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have he := rows 0 hk
  simp [rowG,hold,weight] at he
  obtain ⟨ha,hb⟩ := drive_step_bounds (m:=m) kr (x:=1) le_rfl (by linarith)
  simp only [sub_self,drive,mul_zero,zero_div,sub_zero] at ha hb
  change 0 ≤ drive m k 1 at ha
  change drive m k 1 ≤ 2/(k:ℝ) at hb
  rw [delta,h0,sub_zero,he]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact hb

theorem row_increment {m b : ℝ} {k j : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hm : 30*(k:ℝ) ≤ m) (hu : ‖u‖ ≤ 1) (hj : j+1 < k)
    (rows : Rows m b k u r) :
    let x:ℝ := (j:ℝ)+2
    delta r (j+1) = rowG m k b (x-1) u/(1+rowG m k b x u)*delta r j+
      ((drive m k x-drive m k (x-1):ℝ):ℂ)/(1+rowG m k b x u) := by
  dsimp only
  have kpos : (0:ℝ) < k := by exact_mod_cast hk
  have hxk : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
  have hx : (1:ℝ) ≤ (j:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨ha,ha1⟩ := mark_bounds kpos hb (by positivity : 0 < (j:ℝ)+2) hxk
  have hwt := (weight_bounds (m:=m) hx (by linarith)).1
  have hne := hold_ne _ _ u (show 0 ≤ weight m ((j:ℝ)+2) by linarith) ha ha1 hu
  have he := increment (rows (j+1) hj) (rows j (by omega))
  have hcur : ((j+1:ℕ):ℝ)+1=(j:ℝ)+2 := by push_cast; ring
  have hprev : (j:ℝ)+2-1=(j:ℝ)+1 := by ring
  rw [hcur] at he
  rw [hprev,Complex.ofReal_sub]
  exact he hne

theorem step_norm {m b : ℝ} {k j : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (hj : j+1 < k) (rows : Rows m b k u r) :
    let x:ℝ := (j:ℝ)+2
    ‖delta r (j+1)‖ ≤ (1-1/(3*x))*‖delta r j‖+
      (2/(k:ℝ))/‖1+rowG m k b x u‖ := by
  dsimp only
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have hxk : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
  have hx : (2:ℝ) ≤ (j:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨hv,hv2⟩ := drive_step_bounds (m:=m) kr (show 1 ≤ (j:ℝ)+2 by linarith) (by linarith)
  have ht := sorted_transfer u kr hb hx hxk hm hs hu
  have he := row_increment hk hb hm hu hj rows
  dsimp only at he
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_div ((_:ℝ):ℂ),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
  exact add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    (div_le_div_of_nonneg_right hv2 (norm_nonneg _))

end WastlundQueueDegreeOne
