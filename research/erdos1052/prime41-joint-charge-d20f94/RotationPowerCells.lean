import RotationPowerLadder

/-! Certified 100-bit fixed-point powering for the repeated-41 rotation.
The state stores a binary exponent and two integer mantissas with 200 fractional bits.
Only the mantissas and the two small digit exponents are evaluated by the kernel.
-/
namespace Erdos1052.RotationPowerCells

open RotationPowerLadder

private structure State where
  n : Nat
  k : Nat
  lo : Nat
  hi : Nat

private def advance (a b Q : Nat) (s : State) (r : Nat) : State :=
  let low := s.lo^2 * a^r
  let high := s.hi^2 * a^r
  let denom := Q * b^r
  let shift := if 4*Q*denom ≤ low then 2 else if 2*Q*denom ≤ low then 1 else 0
  let divisor := Q * (b^r * 2^shift)
  ⟨s.n+s.n+r, s.k+s.k+shift, low/divisor, high/divisor+1⟩

private def holds (a b Q : Nat) (s : State) : Prop :=
  Bounds a b Q s.n s.k s.lo s.hi

private theorem advance_sound {a b Q : Nat} {s : State} (r : Nat)
    (hb : 0 < b) (hQ : 0 < Q) (h : holds a b Q s) :
    holds a b Q (advance a b Q s r) := by
  let low := s.lo^2 * a^r
  let high := s.hi^2 * a^r
  let denom := Q * b^r
  let shift := if 4*Q*denom ≤ low then 2 else if 2*Q*denom ≤ low then 1 else 0
  let divisor := Q * (b^r * 2^shift)
  have hdiv : 0 < divisor :=
    Nat.mul_pos hQ (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos (by decide)))
  change Bounds a b Q (s.n+s.n+r) (s.k+s.k+shift) (low/divisor) (high/divisor+1)
  apply Bounds.step h hQ
  · exact Nat.div_mul_le_self low divisor
  · change high ≤ (high/divisor+1)*divisor
    rw [Nat.mul_comm]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ high hdiv)

abbrev scale : Nat := 1000000000000000000000000000000
private def precision := 2^200
private def digits := (List.range 100).reverse.map (fun i => (scale/2^i)%2)
private def evaluate (a b : Nat) : State :=
  digits.foldl (advance a b precision) ⟨0,0,precision,precision⟩

private theorem evaluate_sound {a b : Nat} (hb : 0 < b) : holds a b precision (evaluate a b) := by
  have fold (bits : List Nat) (s : State) (h : holds a b precision s) :
      holds a b precision (bits.foldl (advance a b precision) s) := by
    induction bits generalizing s with
    | nil => exact h
    | cons r rest ih => exact ih _ (advance_sound r hb (by decide) h)
  apply fold
  exact Bounds.zero a b precision

private abbrev strictCert (s : State) (k : Nat) :=
  s.n = scale ∧ s.k = k ∧ precision < s.lo ∧ s.hi < 2*precision

private abbrev weakCert (s : State) (k : Nat) :=
  s.n = scale ∧ s.k = k ∧ precision ≤ s.lo ∧ s.hi < 2*precision

private theorem strictCell {a b k : Nat} (hb : 0 < b) (hc : strictCert (evaluate a b) k) :
    2^k * b^scale < a^scale ∧ a^scale < 2^(k+1) * b^scale := by
  obtain ⟨hn,hk,hlo,hhi⟩ := hc
  have h := Bounds.cell (evaluate_sound (a := a) hb) hb (by decide) hlo hhi
  rw [hn,hk] at h
  exact h

private theorem weakCell {a b k : Nat} (hb : 0 < b) (hc : weakCert (evaluate a b) k) :
    2^k * b^scale ≤ a^scale ∧ a^scale < 2^(k+1) * b^scale := by
  obtain ⟨hn,hk,hlo,hhi⟩ := hc
  have h := Bounds.cell_weak (evaluate_sound (a := a) hb) hb (by decide) hlo hhi
  rw [hn,hk] at h
  exact h

set_option maxRecDepth 4096 in
private theorem slopeCert : strictCert (evaluate 41 32) 357552004618083693165971307522 := by
  decide +kernel

theorem slope_cell :
    2^357552004618083693165971307522 * 32^scale < 41^scale ∧
      41^scale < 2^(357552004618083693165971307522+1) * 32^scale :=
  @strictCell 41 32 357552004618083693165971307522 (by decide) slopeCert

set_option maxRecDepth 4096 in
private theorem shiftCert : strictCert (evaluate 5 4) 321928094887362347870319429489 := by
  decide +kernel

theorem shift_cell :
    2^321928094887362347870319429489 * 4^scale < 5^scale ∧
      5^scale < 2^(321928094887362347870319429489+1) * 4^scale :=
  @strictCell 5 4 321928094887362347870319429489 (by decide) shiftCert

set_option maxRecDepth 4096 in
private theorem capCert : strictCert (evaluate 100006 100000) 86559105706133573143891833 := by
  decide +kernel

theorem cap_cell :
    2^86559105706133573143891833 * 100000^scale < 100006^scale ∧
      100006^scale < 2^(86559105706133573143891833+1) * 100000^scale :=
  @strictCell 100006 100000 86559105706133573143891833 (by decide) capCert

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
private theorem reciprocalCert : weakCert (evaluate (2^761) (2^761-1)) 0 := by
  decide +kernel

set_option exponentiation.threshold 1024 in
theorem reciprocal_cell :
    2^0 * (2^761-1)^scale ≤ (2^761)^scale ∧
      (2^761)^scale < 2^(0+1) * (2^761-1)^scale :=
  @weakCell (2^761) (2^761-1) 0 (by decide +kernel) reciprocalCert

set_option maxRecDepth 4096 in
private theorem jointCapCert :
    strictCert (evaluate 18129 18128) 79581600311927913573401911 := by
  decide +kernel

/-- Binary cell for the ordinary Euler product left after removing the forced support. -/
theorem joint_cap_cell :
    2^79581600311927913573401911 * 18128^scale < 18129^scale ∧
      18129^scale < 2^(79581600311927913573401911+1) * 18128^scale :=
  @strictCell 18129 18128 79581600311927913573401911 (by decide) jointCapCert

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
private theorem correctionCert : weakCert (evaluate (2^760+1) (2^760)) 0 := by
  decide +kernel

set_option exponentiation.threshold 1024 in
/-- Every upper Euler correction costs at most one binary unit at scale 10^30. -/
theorem correction_cell :
    2^0 * (2^760)^scale ≤ (2^760+1)^scale ∧
      (2^760+1)^scale < 2^(0+1) * (2^760)^scale :=
  @weakCell (2^760+1) (2^760) 0 (by decide +kernel) correctionCert

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
private theorem reciprocalCert755 : weakCert (evaluate (2^755) (2^755-1)) 0 := by
  decide +kernel

set_option exponentiation.threshold 1024 in
theorem reciprocal_cell_755 :
    2^0 * (2^755-1)^scale ≤ (2^755)^scale ∧
      (2^755)^scale < 2^(0+1) * (2^755-1)^scale :=
  @weakCell (2^755) (2^755-1) 0 (by decide +kernel) reciprocalCert755

end Erdos1052.RotationPowerCells
