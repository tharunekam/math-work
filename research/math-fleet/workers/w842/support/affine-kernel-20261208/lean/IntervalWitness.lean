import DivisorPalette

/-! Extract actual sizes for the finite-plane coloring from one row of the
divisor certificate. The same gap residue and the same L work for every target
between the two endpoints. All divisions are natural-number divisions. -/
namespace Erickson.AffineDivisor

theorem smallDivisor_pos (L : Nat) : 0 < smallDivisor L := by
  unfold smallDivisor
  split <;> first | decide | (split <;> decide)

/-- These are the exact two upper bounds stored in the residue table.
A positive gap rules out the spurious zero from truncated subtraction. -/
theorem cap_inputs {a q L g : Nat} (ha : 0 < a) (hL : 0 < L) (hg : 0 < g)
    (plane : g ≤ a * q * q - L) (divcap : g ≤ (a * L - 1) / smallDivisor L - L) :
    L + g ≤ a * (q*q) ∧ smallDivisor L * (L + g) < a*L := by
  have haL := Nat.mul_pos ha hL
  have hp : L+g ≤ a*q*q := by omega
  have hd : L+g ≤ (a*L-1) / smallDivisor L := by omega
  have prod := (Nat.le_div_iff_mul_le (smallDivisor_pos L)).mp hd
  rw [Nat.mul_comm (L+g)] at prod
  exact ⟨by simpa only [Nat.mul_assoc] using hp, by omega⟩

/-- This packs the finite-plane dimensions together with exactly the hypotheses
needed by the palette construction. It is uniform in the target of the row. -/
theorem from_interval {lo hi m g a q L : Nat}
    (ha : 0 < a) (hg : 0 < g) (mlo : lo ≤ m) (mhi : m ≤ hi)
    (left : hi ≤ L+q+2) (right : L+2 ≤ lo)
    (cut : a*q < L) (congruent : (L+g) % a = 0)
    (plane : g ≤ a*q*q-L) (divcap : g ≤ (a*L-1)/smallDivisor L-L)
    (sieved : ∀ x, 4 ≤ x → x ≤ a → ¬ x ∣ L) :
    ∃ b r : Nat, q < b ∧ b ≤ q*q ∧ 0 < r ∧ r ≤ q+1 ∧
      m+g = 1+a*b+r ∧
      ∀ x y z, x ≤ a → y ≤ b → z ≤ r → (q < y → z = r) → 1+x*y+z ≠ m := by
  let b := (L+g)/a
  let r := m-1-L
  have anchor : a*b=L+g := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero congruent)
  have target : m = 1+L+r := by dsimp [r]; omega
  obtain ⟨inside,cap⟩ := cap_inputs ha (by omega : 0<L) hg plane divcap
  have enough : q < b := by
    apply Nat.lt_of_not_ge
    intro short
    have h := Nat.mul_le_mul_left a short
    omega
  have fits : b ≤ q*q := by
    apply Nat.le_of_not_gt
    intro large
    have h := Nat.mul_lt_mul_of_pos_left large ha
    omega
  obtain ⟨total, avoid⟩ := witness target (rfl : m+g=m+g) anchor cut sieved cap
  exact ⟨b,r,enough,fits,by dsimp [r]; omega,by dsimp [r]; omega,total,avoid⟩

end Erickson.AffineDivisor
#print axioms Erickson.AffineDivisor.cap_inputs
#print axioms Erickson.AffineDivisor.from_interval
