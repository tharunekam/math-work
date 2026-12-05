import ForcedEastCone
import Rule30WestInverse

/-! Compare finite western reconstructions when the last center bit changes. The forced eastern trace extends the comparison to full sample windows. -/

namespace W51.WestInverse

private theorem xor_with_fixed (x y z : Bool) : xor x z = xor y z ↔ x = y := by
  cases x <;> cases y <;> cases z <;> decide

/-- The latest center sample occurs only on the successive left inputs of
XOR. Once the shorter history agrees, equality of the decoded depth is
equivalent to equality of that single latest center bit. -/
theorem decode_last_iff (c e c' e' : ℕ → Bool) (d s : ℕ)
    (hc : ∀ i < s + d, c i = c' i) (he : ∀ i < s + d, e i = e' i) :
    decode c e d s = decode c' e' d s ↔ c (s + d) = c' (s + d) := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases d with
      | zero =>
        change (xor (c (s + 1)) (c s || e s) = xor (c' (s + 1)) (c' s || e' s)) ↔ _
        rw [hc s (by omega), he s (by omega), xor_with_fixed]
      | succ k =>
        have hshort : ∀ i ≤ s + (k + 1), c i = c' i := fun i hi => hc i (by omega)
        have heshort : ∀ i < s + (k + 1), e i = e' i := fun i hi => he i (by omega)
        have hmid := decode_local c e c' e' (s + (k + 1)) (k + 1) s hshort heshort (by omega)
        have hlow := decode_local c e c' e' (s + (k + 1)) k s hshort heshort (by omega)
        have htop := ih (k + 1) (by omega) (s + 1)
          (fun i hi => hc i (by omega)) (fun i hi => he i (by omega))
        have hs : s + 1 + (k + 1) = s + (k + 2) := by omega
        rw [decode_two c e k s, decode_two c' e' k s, hmid, hlow, xor_with_fixed]
        simpa only [hs] using htop

/-- Under any candidate center stream, start its eastern half from the true
snapshot at time `N`. Agreement of center samples through `k` suffices for
the predicted eastern neighbor at `k` to equal the true one. -/
theorem forced_east_one_agrees (N k : ℕ) (c : ℕ → Bool)
    (hc : ∀ u ≤ k, c u = Rule30.centerColumn (N + u)) :
    W51.ForcedEast.east c (fun j => Rule30.state N ((j + 1 : ℕ) : ℤ)) k 1 =
      Rule30.state (N + k) 1 := by
  let C : ℕ → Bool := fun u => Rule30.centerColumn (N + u)
  let a : ℕ → Bool := fun j => Rule30.state N ((j + 1 : ℕ) : ℤ)
  have hstart : ∀ i, i ≤ 1 + k → W51.ForcedEast.east c a 0 i = W51.ForcedEast.east C a 0 i := by
    intro i _
    cases i with
    | zero => exact hc 0 (Nat.zero_le k)
    | succ i => rfl
  have hcone := W51.ForcedEast.shrinking_cone c C a a 0 k 1
    (fun u _ hu => hc u (by omega)) hstart 1 (by omega)
  have hm : W51.ForcedEast.east c a k 1 = W51.ForcedEast.east C a k 1 := by
    simpa only [Nat.zero_add] using hcone
  exact hm.trans (W51.ForcedEast.canonical_restart N k 1)

/-- A finite necessary and sufficient test for a proposed center prefix.
Compute its eastern neighbor from the boundary-driven true restart, then
decode the west at each depth. The tests through `K` pass exactly when the
entire proposed prefix through `K` is correct. -/
theorem forced_window_iff (N K : ℕ) (c : ℕ → Bool) :
    let e := fun u => W51.ForcedEast.east c (fun j => Rule30.state N ((j + 1 : ℕ) : ℤ)) u 1
    (∀ d ≤ K, decode c e d 0 = Rule30.state N (-(d : ℤ))) ↔
      ∀ i ≤ K, c i = Rule30.centerColumn (N + i) := by
  dsimp only
  let E : ℕ → Bool := fun u => W51.ForcedEast.east c (fun j => Rule30.state N ((j + 1 : ℕ) : ℤ)) u 1
  let C : ℕ → Bool := fun u => Rule30.centerColumn (N + u)
  let A : ℕ → Bool := fun u => Rule30.state (N + u) 1
  change (∀ d ≤ K, decode c E d 0 = Rule30.state N (-(d : ℤ))) ↔ ∀ i ≤ K, c i = C i
  constructor
  · intro test i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hc : ∀ j < i, c j = C j := fun j hj => ih j hj (by omega)
      have he : ∀ j < i, E j = A j := fun j hj =>
        forced_east_one_agrees N j c (fun u hu => hc u (by omega))
      have hrow : decode c E i 0 = decode C A i 0 :=
        (test i hi).trans (decode_true N i 0).symm
      have hlast := decode_last_iff c E C A i 0
        (by simpa only [Nat.zero_add] using hc) (by simpa only [Nat.zero_add] using he)
      simpa only [Nat.zero_add] using hlast.mp hrow
  · intro hc d hd
    exact window_test N K c E hc (fun u hu => forced_east_one_agrees N u c
      (fun j hj => hc j (by omega))) d hd

end W51.WestInverse
