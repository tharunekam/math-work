import FormalConjectures.Other.Rule30

/-! Recover western cells from a center trace and its eastern neighbor. The finite reconstruction records exactly which time samples each depth uses. -/

namespace W51.WestInverse

/-- Starting with a center trace and the trace one site to its right,
decode the trace at depth d to the west. Depth zero is the center. -/
def decode (c e : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => c
  | 1 => fun s => xor (c (s + 1)) (c s || e s)
  | d + 2 => fun s => xor (decode c e (d + 1) (s + 1))
      (decode c e (d + 1) s || decode c e d s)

theorem decode_two (c e : ℕ → Bool) (k s : ℕ) :
    decode c e (k + 2) s = xor (decode c e (k + 1) (s + 1))
      (decode c e (k + 1) s || decode c e k s) := rfl

private theorem undo (l q : Bool) : xor (xor l q) q = l := by
  cases l <;> cases q <;> rfl

private theorem recover (t : ℕ) (i : ℤ) :
    xor (Rule30.state (t + 1) i) (Rule30.state t i || Rule30.state t (i + 1)) =
    Rule30.state t (i - 1) := undo _ _

theorem decode_true (N d s : ℕ) :
    decode (fun u => Rule30.centerColumn (N + u))
      (fun u => Rule30.state (N + u) 1) d s =
      Rule30.state (N + s) (-(d : ℤ)) := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases d with
      | zero =>
        change xor (xor (Rule30.state (N + s) (-1))
          (Rule30.state (N + s) 0 || Rule30.state (N + s) 1))
          (Rule30.state (N + s) 0 || Rule30.state (N + s) 1) = _
        exact undo _ _
      | succ k =>
        rw [decode_two _ _ k s, ih (k + 1) (by omega) (s + 1), ih (k + 1) (by omega) s,
          ih k (by omega) s]
        have h := recover (N + s) (-((k + 1 : ℕ) : ℤ))
        rw [show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by omega,
          show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega] at h
        exact h

/-- Only center samples through s+d and eastern samples strictly before
s+d enter the decoded bit. This includes the empty eastern window at d=0. -/
theorem decode_local (c e c' e' : ℕ → Bool) (K d s : ℕ)
    (hc : ∀ i ≤ K, c i = c' i) (he : ∀ i < K, e i = e' i)
    (hs : s + d ≤ K) : decode c e d s = decode c' e' d s := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    cases d with
    | zero => exact hc s (by omega)
    | succ d =>
      cases d with
      | zero =>
        change xor (c (s + 1)) (c s || e s) = xor (c' (s + 1)) (c' s || e' s)
        rw [hc _ (by omega), hc s (by omega), he s (by omega)]
      | succ k =>
        rw [decode_two c e k s, decode_two c' e' k s]
        rw [ih (k + 1) (by omega) (s + 1) (by omega),
          ih (k + 1) (by omega) s (by omega), ih k (by omega) s (by omega)]

/-- Every candidate center/east prefix agreeing with the singleton through
the observation window decodes to the actual initial west at each tested depth. -/
theorem window_test (N K : ℕ) (c e : ℕ → Bool)
    (hc : ∀ i ≤ K, c i = Rule30.centerColumn (N + i))
    (he : ∀ i < K, e i = Rule30.state (N + i) 1)
    (d : ℕ) (hd : d ≤ K) : decode c e d 0 = Rule30.state N (-(d : ℤ)) := by
  exact (decode_local _ _ _ _ K d 0 hc he (by omega)).trans (decode_true N d 0)

#print axioms window_test

end W51.WestInverse
