import QueueUpperAtomHistory
import QueueUpperAtomBridge

noncomputable section
open scoped BigOperators
namespace WastlundQueueUpperAtom
open WastlundQueueUpperEnvelope WastlundQueueOccupationRow WastlundQueueDeathFlux

private theorem sat_top {k d : ℝ} (hk : 0 < k) (hd : d < k) : deathTop k k d = 1 := by
  unfold deathTop
  exact div_self (mul_ne_zero hk.ne' (sub_pos.mpr hd).ne')

theorem saturated_extra {k n i r : ℕ} (hn : k ≤ n) (hi : i < k) (hr : r+1 < i) :
    extraGate k n k i r = 0 := by
  let d := i-(r+1)
  have hd : 0 < d := by dsimp [d]; omega
  have hid : d < i := by dsimp [d]; omega
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hi' : (i:ℝ) < k := by exact_mod_cast hi
  have hd₁ : (d:ℝ) < i := by exact_mod_cast hid
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hk' := (hd'.trans hd₁).trans hi'
  have hs : 0 < (n:ℝ)-k+i := by linarith
  have hmd := sub_pos.mpr (hd₁.trans hi')
  have hg := death_gap (m:=(k:ℝ)) (d:=(d:ℝ)) hk'.ne' hs.ne' hmd.ne'
  change slotAtom (alpha k n k i d) (deathTop k k d) = 0
  rw [sat_top hk' (hd₁.trans hi')] at hg ⊢
  apply unit_slot
  have hp : 0 < (k:ℝ)*(k-i)*(n-k+d)/(k*((n:ℝ)-k+i)*(k-(d:ℝ))) :=
    div_pos (mul_pos (mul_pos hk' (sub_pos.mpr hi')) (by linarith)) (mul_pos (mul_pos hk' hs) hmd)
  linarith

theorem saturated_lower {k n : ℕ} (hn : k ≤ n) (i : ℕ) (hi : i < k)
    (r : ℕ) (hr : r < i) : gatedStages k n k i r = 0 := by
  induction i generalizing r with
  | zero => omega
  | succ i ih =>
    have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hsi : ((i+1:ℕ):ℝ) < k := by exact_mod_cast hi
    cases r with
    | zero =>
      simp only [gatedStages,gatedRow,extinctGate,if_pos hi,sat_top hk hsi,
        unit_slot zero_lt_one,Complex.ofReal_zero,zero_mul]
    | succ r =>
      have hr' : r < i := by omega
      have hh : i+1-r=(i-r)+1 := by omega
      rw [gatedStages,gatedRow,hh,gatedDown,ih (by omega) r hr',
        saturated_extra hn hi hr,Complex.ofReal_zero]
      simp

theorem final_input (s n j : ℕ) (hn : j+1 ≤ n) (r : ℕ) (hr : r < j+1) :
    (firstGate (s+(j+1)) n (j+1) (j+1) r:ℂ)*gatedStages (s+(j+1)) n (j+1) j r =
      topInput (j+1) (mass (s+(j+1)) n (j+1) 0 j 0) r := by
  by_cases he : r=j
  · subst r
    rw [top_gate (by omega) (by omega) hn j le_rfl,gated_top (by omega) (by omega) hn j (by omega)]
    simp [topInput,mass]
  · have h₁ : r < j := by omega
    have hh : r+1 < j+1 := by omega
    rw [topInput,if_neg hh.ne]
    cases s with
    | zero =>
      simp only [Nat.zero_add,saturated_lower hn j (by omega) r h₁,mul_zero]
    | succ s =>
      rw [last_kills_lower (by omega) hn hh,Complex.ofReal_zero,zero_mul]

/-- The full gated history, including histories that die out before a row horizon,
reduces to the ordinary point-source terminal row with no earlier deaths. -/
theorem final_row (s n j : ℕ) (hn : j+1 ≤ n) (h : ℕ) :
    gatedStages (s+(j+1)) n (j+1) (j+1) h =
      endpoint s (occupations (j+1) s 0 (topInput (j+1)
        (mass (s+(j+1)) n (j+1) 0 j 0))) h := by
  let a := firstGate (s+(j+1)) n (j+1) (j+1)
  let b := extraGate (s+(j+1)) n (j+1) (j+1)
  let e := gatedStages (s+(j+1)) n (j+1) j
  let f := topInput (j+1) (mass (s+(j+1)) n (j+1) 0 j 0)
  have row (r : ℕ) : gatedDown s a b e (j+1-r) r = occupations (j+1) s 0 f r := by
    apply down_as_ordinary
    · intro q h₁ h₂
      exact final_input s n j hn q (by omega)
    · intro q h₁ h₂
      exact last_extra (by omega) (by omega) hn (by omega)
  rw [gatedStages,show s+(j+1)-(j+1)=s by omega]
  cases h with
  | zero =>
    change (extinctGate (s+(j+1)) (j+1) (j+1):ℂ)*gatedDown s a b e (j+1) 0 = _
    simpa [extinctGate,endpoint] using row 0
  | succ r =>
    exact congrArg (fun v : ℂ => (s:ℂ)*v) (row r)

theorem all_history_atom (s n j : ℕ) (hn : j+1 ≤ n) :
    (∑ h ∈ Finset.range (j+1+1),
      gatedStages (s+(j+1)) n (j+1) (j+1) h * (unused (j+1) s h:ℂ)) =
      ((j+1).factorial:ℂ)/(j+1:ℕ)^(j+1) := by
  simpa only [final_row s n j hn] using actual_terminal_sum s n j hn

end WastlundQueueUpperAtom
