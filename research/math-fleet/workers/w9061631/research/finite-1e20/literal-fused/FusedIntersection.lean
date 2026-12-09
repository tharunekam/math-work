import Init
namespace SierpinskiFusedNumerical
structure BasisPattern where
  q : Nat
  mask : Nat
  inv : Nat
  basis : Nat

def basisRow (_M W : Nat) (e : BasisPattern) (r : Nat) : Nat :=
  (e.basis / 2^((e.inv*r)%e.q)) % 2^W

private def shiftedRow (e : BasisPattern) (r : Nat) : Nat :=
  e.basis >>> ((e.inv*r)%e.q)

private theorem shiftedRow_bit {i W : Nat} (M : Nat) (e : BasisPattern) (r : Nat)
    (hi : i < W) : (shiftedRow e r).testBit i = (basisRow M W e r).testBit i := by
  simp only [shiftedRow, basisRow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    hi, decide_true, Bool.true_and]

private def intersectRows (r : Nat) : List BasisPattern → Nat → Nat
  | [], cap => cap
  | e :: es, cap =>
    if cap = 0 then 0 else intersectRows r es (cap &&& shiftedRow e r)

private theorem intersectRows_bit {r i : Nat} {es : List BasisPattern} {cap : Nat}
    (hc : cap.testBit i = true) (hr : ∀ e ∈ es, (shiftedRow e r).testBit i = true) :
    (intersectRows r es cap).testBit i = true := by
  induction es generalizing cap with
  | nil => exact hc
  | cons e es ih =>
    have hcap : cap ≠ 0 := by
      intro h
      simp [h] at hc
    rw [intersectRows, if_neg hcap]
    apply ih
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hc, hr e (by simp)⟩
    · intro v hv
      exact hr v (by simp [hv])

#print axioms shiftedRow_bit
#print axioms intersectRows_bit
end SierpinskiFusedNumerical
