import Init

namespace W402.PackedSignatures

def marker : Nat := 2^5 ||| 2^11 ||| 2^17 ||| 2^23 ||| 2^29

def fields (a b c d e : Nat) : Nat := 64*(64*(64*(64*e+d)+c)+b)+a

def flags (n : Nat) : Prop :=
  n.testBit 5 = true ∧ n.testBit 11 = true ∧ n.testBit 17 = true ∧
  n.testBit 23 = true ∧ n.testBit 29 = true

private theorem bit_marker (i : Nat) : marker.testBit i = true ↔
    i = 5 ∨ i = 11 ∨ i = 17 ∨ i = 23 ∨ i = 29 := by
  simp only [marker, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true_iff, decide_eq_true_eq]
  omega

private theorem mask_iff (n : Nat) : n &&& marker = marker ↔ flags n := by
  constructor
  · intro h
    have one (i : Nat) (hi : marker.testBit i = true) : n.testBit i = true := by
      have eq := congrArg (fun z : Nat => z.testBit i) h
      change (n &&& marker).testBit i = marker.testBit i at eq
      simpa only [Nat.testBit_and, hi, Bool.and_true] using eq
    exact ⟨one 5 (by decide), one 11 (by decide), one 17 (by decide), one 23 (by decide), one 29 (by decide)⟩
  · intro h
    obtain ⟨a,b,c,d,e⟩ := h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases atBit : marker.testBit i with
    | false => simp
    | true =>
      have cases := (bit_marker i).mp atBit
      rcases cases with rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem extract (a b c d e : Nat) (ha : a < 2^6) (hb : b < 2^6)
    (hc : c < 2^6) (hd : d < 2^6) :
    flags (fields a b c d e) ↔ a.testBit 5 = true ∧ b.testBit 5 = true ∧
      c.testBit 5 = true ∧ d.testBit 5 = true ∧ e.testBit 5 = true := by
  change flags (2^6 * (2^6 * (2^6 * (2^6 * e + d) + c) + b) + a) ↔ _
  simp [flags, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ hd]

private theorem flag_iff (a b : Nat) (ha : a < 32) (hb : b < 32) :
    (b+32-a).testBit 5 = true ↔ a ≤ b := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change (b+32-a)/32%2 = 1 ↔ a ≤ b
  omega

/-- One guarded subtraction tests all five threshold inequalities for the graph signatures. -/
theorem dominates (a b c d e f g h i j : Nat)
    (ha : a < 32) (hb : b < 32) (hc : c < 32) (hd : d < 32) (he : e < 32)
    (hf : f < 32) (hg : g < 32) (hh : h < 32) (hi : i < 32) (hj : j < 32) :
    ((fields f g h i j + 0x20820820 - fields a b c d e) &&& 0x20820820 = 0x20820820) ↔
      a ≤ f ∧ b ≤ g ∧ c ≤ h ∧ d ≤ i ∧ e ≤ j := by
  have packed : fields f g h i j + 0x20820820 - fields a b c d e =
      fields (f+32-a) (g+32-b) (h+32-c) (i+32-d) (j+32-e) := by
    unfold fields
    omega
  rw [packed]
  change (_ &&& marker = marker) ↔ _
  rw [mask_iff, extract _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    flag_iff a f ha hf, flag_iff b g hb hg, flag_iff c h hc hh, flag_iff d i hd hi, flag_iff e j he hj]

end W402.PackedSignatures

#print axioms W402.PackedSignatures.dominates
