import QueueUpperAtomPrefix
import QueueUpperAtomTerminal

noncomputable section
open scoped BigOperators
namespace WastlundQueueUpperAtom
open WastlundQueueUpperEnvelope WastlundQueueDeathFlux WastlundQueueOccupationRow

/-- Actual input at the last stage after restricting to no earlier death. -/
def topInput (k : ℕ) (p : ℂ) (r : ℕ) : ℂ := if r+1=k then p else 0

theorem actual_prefix (s n j : ℕ) (hn : j+1 ≤ n) :
    mass (s+(j+1)) n (j+1) 0 j 0 =
      ((ladder (s:ℝ) (j+1)/((s:ℝ)+(j+1:ℕ))^(j+1):ℝ):ℂ) := by
  rw [no_early_prefix (by omega) (by omega) hn j (by omega),ladder_nat]
  push_cast
  ring

/-- The literal scalar atom of a padded death slot. Its index is the
cumulative death count k-h and its missing population is h. -/
theorem missing_slot {k h : ℕ} (hk : 0 < k) (hh : 0 < h) (hhk : h ≤ k) (s : ℝ) (hs : 0 ≤ s) :
    slotAtom 0 (deathTop (s+(k:ℝ)) (k:ℝ) ((k-h:ℕ):ℝ)) =
      (((k-h:ℕ):ℝ)*s)/((k:ℝ)*(s+(h:ℝ))) := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hh0 : 0 < (h:ℝ) := by exact_mod_cast hh
  have hden : s+(h:ℝ) ≠ 0 := (add_pos_of_nonneg_of_pos hs hh0).ne'
  simp only [slotAtom,zero_ne_one,if_false,sub_zero,div_one,deathTop,Nat.cast_sub hhk]
  rw [show s+(k:ℝ)-((k:ℝ)-(h:ℝ)) = s+(h:ℝ) by ring]
  field_simp [hk0,hden] <;> ring

private theorem reach_first (s : ℝ) (h l : ℕ) :
    reach s h (l+1) = ((h+1:ℕ):ℝ)/(s+(h+1:ℕ))*reach s (h+1) l := by
  induction l with
  | zero => simp [reach]
  | succ l ih =>
    change ((h+(l+1)+1:ℕ):ℝ)/(s+(h+(l+1)+1:ℕ))*reach s h (l+1) =
      ((h+1:ℕ):ℝ)/(s+(h+1:ℕ))*((((h+1)+l+1:ℕ):ℝ)/(s+((h+1)+l+1:ℕ))*reach s (h+1) l)
    rw [ih,show h+(l+1)+1=(h+1)+l+1 by omega]
    ring

/-- State occupation in the genuine finite row with a point-mass input. -/
theorem terminal_occupation (s : ℕ) (p : ℂ) (l r : ℕ) :
    descend s 0 (topInput (r+l+1) p) (l+1) r =
      p*(reach (s:ℝ) (r+1) l:ℂ)/((s:ℂ)+(r+1:ℕ)) := by
  induction l generalizing r with
  | zero =>
    simp [descend,topInput,rate,reach]
  | succ l ih =>
    have hne : r+1 ≠ r+(l+1)+1 := by omega
    rw [descend,show topInput (r+(l+1)+1) p r = 0 by simp [topInput,hne],zero_add,
      show r+(l+1)+1=(r+1)+l+1 by omega,ih,reach_first]
    simp only [rate,mul_zero,sub_zero,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_add,Nat.cast_add,Nat.cast_one,Complex.ofReal_one]
    ring

/-- Padded weight attached to a terminal endpoint. -/
def unused (k : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 => missing k s h

theorem endpoint_padded {k h : ℕ} (hk : 0 < k) (hh : h ≤ k) (s : ℕ) (p : ℂ) :
    endpoint s (occupations k s 0 (topInput k p)) h * (unused k s h:ℂ) =
      p * (reach s h (k-h):ℂ) * (stopPad k s h:ℂ) := by
  cases h with
  | zero =>
    have hk₁ : 0+(k-1)+1=k := by omega
    have h := terminal_occupation s p (k-1) 0
    rw [hk₁,show k-1+1=k by omega] at h
    simp only [endpoint,occupations,Nat.sub_zero,unused,Complex.ofReal_one,mul_one,stopPad]
    rw [h,show reach (s:ℝ) 0 k = (1/((s:ℝ)+1))*reach (s:ℝ) 1 (k-1) by
      conv_lhs => rw [← show k-1+1=k by omega]
      simpa using reach_first (s:ℝ) 0 (k-1)]
    push_cast
    ring
  | succ h =>
    have he : h+(k-(h+1))+1=k := by omega
    have hocc := terminal_occupation s p (k-(h+1)) h
    rw [he,show k-(h+1)+1=k-h by omega] at hocc
    simp only [endpoint,occupations,unused,stopPad]
    rw [hocc]
    push_cast
    ring

/-- The actual final zero-price queue with its true no-early-death entrance,
including horizon and padded slot weights, has the binomial atomic sum. -/
theorem actual_terminal_sum (s n j : ℕ) (hn : j+1 ≤ n) :
    (∑ h ∈ Finset.range (j+1+1),
      endpoint s (occupations (j+1) s 0
        (topInput (j+1) (mass (s+(j+1)) n (j+1) 0 j 0))) h *
        (unused (j+1) s h:ℂ)) = (((j+1).factorial:ℂ)/(j+1:ℕ)^(j+1)) := by
  have hsum := terminal_sum (k:=j+1) (by omega) (s:ℝ) (by positivity)
  calc
    _ = ∑ h ∈ Finset.range (j+1+1), (terminalAtom (j+1) (s:ℝ) h:ℂ) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [endpoint_padded (by omega) (by have := Finset.mem_range.mp hh; omega),actual_prefix s n j hn]
      simp [terminalAtom]
    _ = _ := by
      have h := congrArg (fun x : ℝ => (x:ℂ)) hsum
      push_cast at h ⊢
      exact h

end WastlundQueueUpperAtom
