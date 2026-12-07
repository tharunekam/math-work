import QueueUpperEnvelope
import QueueDeathFlux

noncomputable section
namespace WastlundQueueUpperAtom
open WastlundQueueUpperEnvelope WastlundQueueDeathFlux WastlundQueueOccupationRow

/-- Atom in a single paired holding, including a common unit pole. -/
def slotAtom (a r : ℝ) : ℝ := if a = 1 then 1 else (1-r)/(1-a)

theorem unit_slot {a : ℝ} (ha : a < 1) : slotAtom a 1 = 0 := by
  simp [slotAtom, ha.ne]

theorem matched_slot (a : ℝ) : slotAtom a a = 1 := by
  by_cases h : a=1
  · simp [slotAtom,h]
  · simp [slotAtom,h,sub_ne_zero.mpr (Ne.symm h)]

/-- If the large dimension exceeds the rank, the last row kills every path entering
with a positive cumulative death count. -/
theorem early_death_last_row {m n k d : ℝ} (hd : 0 < d) (hdk : d < k)
    (hm : k < m) (hn : k ≤ n) :
    slotAtom (alpha m n k k d) (rowTop n k k) = 0 := by
  have hk := hd.trans hdk
  have hp := hk.trans_le hn
  have hs : 0 < n-k+k := by linarith
  have hmd := sub_pos.mpr (hdk.trans hm)
  have hg := row_gap (m:=m) (d:=d) hk.ne' hs.ne' hmd.ne'
  have hu : rowTop n k k = 1 := by
    unfold rowTop
    rw [sub_add_cancel]
    field_simp [hk.ne',hp.ne'] <;> ring
  rw [hu] at hg ⊢
  apply unit_slot
  have hpos : 0 < n*d*(m-k)/(k*(n-k+k)*(m-d)) :=
    div_pos (mul_pos (mul_pos hp hd) (sub_pos.mpr hm)) (mul_pos (mul_pos hk hs) hmd)
  linarith

theorem saturated_deathTop {k : ℝ} (hk : 1 < k) : deathTop k k 1 = 1 := by
  unfold deathTop
  exact div_self (mul_ne_zero (by linarith) (by linarith))

/-- At saturation the first premature death in a row above one has a following
holding strictly below the unit reference. -/
theorem early_death_saturated {n k i : ℝ} (hi : 1 < i) (hik : i < k) (hn : k ≤ n) :
    slotAtom (alpha k n k i 1) (deathTop k k 1) = 0 := by
  have hk : 0 < k := by linarith
  have hs : 0 < n-k+i := by linarith
  have hmd : 0 < k-1 := by linarith
  have hg := death_gap (m:=k) (d:=1) hk.ne' hs.ne' hmd.ne'
  rw [saturated_deathTop (hi.trans hik)] at hg ⊢
  apply unit_slot
  have hpos : 0 < k*(k-i)*(n-k+1)/(k*(n-k+i)*(k-1)) :=
    div_pos (mul_pos (mul_pos hk (sub_pos.mpr hik)) (by linarith)) (mul_pos (mul_pos hk hs) hmd)
  linarith

/-- The first premature death in row one has no following positive holding. -/
theorem early_death_absent {k : ℝ} (hk : 1 < k) : slotAtom 0 (deathTop k k 1) = 0 := by
  rw [saturated_deathTop hk]
  exact unit_slot zero_lt_one

/-- Actual price-zero queue mass at cumulative death count zero through stage i.
The redundant top factor m/m gives exactly the rising prefix used in the terminal sum. -/
theorem no_early_prefix {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (i : ℕ) (hi : i ≤ k) :
    mass m n k 0 i 0 = (m.descFactorial (i+1) : ℂ)/(m:ℂ)^(i+1) := by
  have hmp : 0 < m := hk.trans_le hm
  have hm0 : (m:ℂ) ≠ 0 := by exact_mod_cast hmp.ne'
  have hz : ‖(0:ℂ)‖ < ((m:ℝ)*n)/k := by
    rw [norm_zero]
    exact div_pos (mul_pos (by exact_mod_cast hmp) (by exact_mod_cast hk.trans_le hn))
      (by exact_mod_cast hk)
  induction i with
  | zero => simp [mass,stages,Nat.descFactorial_succ,hm0]
  | succ i ih =>
    have hf := noDeath m n k i 0 hk hm hn hi hz
    simp only [price,zero_div,mul_zero,sub_zero] at hf
    rw [ih (by omega)] at hf
    rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
    apply mul_left_cancel₀ hm0
    rw [hf]
    field_simp [hm0] <;> ring

end WastlundQueueUpperAtom
