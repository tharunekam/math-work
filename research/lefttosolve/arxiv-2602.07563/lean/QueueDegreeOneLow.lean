import QueueDegreeOneGap
import QueueDegreeOneAbel
import QueueDegreeOneRows
import QueueDegreeOneEnergy

noncomputable section
namespace WastlundQueueDegreeOne
open WastlundQueueHarmonicEnergy

def equilibrium (m k b x : ℝ) (u : ℂ) := (forcing m x:ℂ)/denom m k b x u
def budget (m k b x : ℝ) := 3*forcing m x+9*(du m x+dv m k b x)

theorem equilibrium_bounds {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b) (hbk : b ≤ k)
    (hx : 2 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hu : ‖u‖ ≤ 1) :
    ‖equilibrium m k b x u‖ ≤ 5 ∧ 0 ≤ budget m k b x ∧ budget m k b x ≤ 51 := by
  obtain ⟨hf0,hf2,hU0,hU2,hV0,hV3⟩ := low_coeff_bounds (m:=m) hk hb hbk hx (by linarith)
  have hd := low_denom u hk hb hbk hx hxk hm hu
  unfold equilibrium budget
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf0]
  exact ⟨(div_le_iff₀ (by linarith)).mpr (by linarith),by linarith,by linarith⟩

theorem equilibrium_variation {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b) (hbk : b ≤ k)
    (hx : 3 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hu : ‖u‖ ≤ 1) :
    ‖equilibrium m k b x u-equilibrium m k b (x-1) u‖ ≤ budget m k b x-budget m k b (x-1) := by
  obtain ⟨hg0,hg2,_,_,_,_⟩ := low_coeff_bounds (m:=m) hk hb hbk (by linarith : 2 ≤ x-1) (by linarith)
  obtain ⟨hf,hU,hV⟩ := low_coeff_step (m:=m) hk hb hbk hx (by linarith)
  have hd := denominator_variation hU hV hu
  have v := divided_variation hg0 hf hg2 (low_denom u hk hb hbk (by linarith : 2 ≤ x) hxk hm hu)
    (low_denom u hk hb hbk (by linarith : 2 ≤ x-1) (by linarith) hm hu) hd
  unfold equilibrium budget
  linarith only [v]

theorem scaled_increment {m b : ℝ} {k j : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k) (hm : 30*(k:ℝ) ≤ m)
    (hu : ‖u‖ ≤ 1) (hj : j+1 < k) (rows : Rows m b k u r) :
    let x:ℝ := (j:ℝ)+2
    (k:ℂ)*delta r (j+1)-equilibrium m k b x u =
      rowG m k b (x-1) u/(1+rowG m k b x u)*((k:ℂ)*delta r j-equilibrium m k b x u) := by
  let x:ℝ := (j:ℝ)+2
  change (k:ℂ)*delta r (j+1)-equilibrium m k b x u =
    rowG m k b (x-1) u/(1+rowG m k b x u)*((k:ℂ)*delta r j-equilibrium m k b x u)
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have hx : 2 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have hxk : x ≤ k := by dsimp [x]; exact_mod_cast (show j+2 ≤ k by omega)
  have hp := low_denom u kr hb hb1 hx hxk hm hu
  have hD : denom m k b x u ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨ha,ha1⟩ := mark_bounds kr hb (by linarith : 0 < x) hxk
  have ht := (weight_bounds (m:=m) (by linarith : 1 ≤ x) (by linarith)).1
  have hZ := hold_ne _ _ u (by linarith : 0 ≤ weight m x) ha ha1 hu
  have eq := row_increment hk hb hm hu hj rows
  change delta r (j+1)=rowG m k b (x-1) u/(1+rowG m k b x u)*delta r j+
    ((drive m k x-drive m k (x-1):ℝ):ℂ)/(1+rowG m k b x u) at eq
  have he := (differences (m:=m) kr hb hx (by linarith)).2.2
  have hcast := congrArg Complex.ofReal he
  push_cast at hcast
  apply recenter_step (G:=rowG m k b (x-1) u) (Z:=1+rowG m k b x u)
    (D:=(forcing m x:ℂ)) hZ
  · rw [eq,←hcast]
    push_cast
    ring
  · rw [←denom_eq u kr hb hx (by linarith)]
    unfold equilibrium
    field_simp [hD]

theorem low_tracker {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (rows : Rows m b k u r) (j : ℕ) (hj : j+1 < k) :
    ‖(k:ℂ)*delta r (j+1)-equilibrium m k b ((j:ℝ)+2) u‖ ≤ budget m k b ((j:ℝ)+2) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  induction j with
  | zero =>
    have h := scaled_increment hk hb hb1 hm hu hj rows
    have hzero : rowG m k b (2-1) u=0 := by norm_num [rowG,hold,weight]
    simp only [Nat.cast_zero,zero_add] at h
    rw [hzero,zero_div,zero_mul] at h
    have hz := (equilibrium_bounds (m:=m) u kr hb hb1 (x:=2) le_rfl (by exact_mod_cast (show 2 ≤ k by omega)) hm hu).2.1
    simpa only [Nat.cast_zero,zero_add,h,norm_zero] using hz
  | succ j ih =>
    let x : ℝ := (j:ℝ)+3
    have hx : 3 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hxk : x ≤ k := by dsimp [x]; exact_mod_cast (show j+3 ≤ k by omega)
    have h₁ : (((j+1:ℕ):ℝ)+2)=x := by dsimp [x]; push_cast; ring
    have h₂ : (j:ℝ)+2=x-1 := by dsimp [x]; ring
    have he := scaled_increment hk hb hb1 hm hu hj rows
    dsimp only at he
    rw [h₁] at he ⊢
    rw [he,norm_mul]
    have ht := sorted_transfer u kr hb (by linarith : 2 ≤ x) hxk hm hs hu
    have ht1 : ‖rowG m k b (x-1) u/(1+rowG m k b x u)‖ ≤ 1 :=
      ht.trans (sub_le_self _ (div_nonneg (by norm_num) (by linarith)))
    apply (mul_le_of_le_one_left (norm_nonneg _) ht1).trans
    have hprev := ih (by omega)
    rw [h₂] at hprev
    have hv := equilibrium_variation u kr hb hb1 hx hxk hm hu
    rw [norm_sub_rev] at hv
    have ht' := norm_add_le ((k:ℂ)*delta r (j+1)-equilibrium m k b (x-1) u)
      (equilibrium m k b (x-1) u-equilibrium m k b x u)
    rw [sub_add_sub_cancel] at ht'
    linarith only [ht',hprev,hv]

theorem low_steps {m b : ℝ} {k : ℕ} {u : ℂ} {r : ℕ→ℂ}
    (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k) (hm : 30*(k:ℝ) ≤ m) (hs : b+k ≤ m)
    (hu : ‖u‖ ≤ 1) (h0 : r 0=0) (rows : Rows m b k u r) (j : ℕ) (hj : j < k) :
    ‖delta r j‖ ≤ layer k (j+1) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  apply (le_div_iff₀ kr).mpr
  have non := nonneg k (k-(j+1))
  cases j with
  | zero =>
    have h := (le_div_iff₀ kr).mp (first_step hk hm h0 rows)
    linarith
  | succ j =>
    have hx : (2:ℝ) ≤ (j:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hxk : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
    obtain ⟨hp,_,hbudget⟩ := equilibrium_bounds (m:=m) u kr hb hb1 hx hxk hm hu
    have ht := low_tracker hk hb hb1 hm hs hu rows j hj
    have hz := norm_add_le ((k:ℂ)*delta r (j+1)-equilibrium m k b ((j:ℝ)+2) u)
      (equilibrium m k b ((j:ℝ)+2) u)
    rw [sub_add_cancel,norm_mul,Complex.norm_natCast] at hz
    nlinarith only [hz,hp,hbudget,ht,non]

end WastlundQueueDegreeOne
