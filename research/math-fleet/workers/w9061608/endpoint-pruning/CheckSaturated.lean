import Init

namespace W402.EndpointMasks

def removeLast (row used active : Nat) : Nat :=
  (active ^^^ (active &&& row)) ||| (active &&& used)

def sweepRows (neighbors : Nat → List Nat) (masks : Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, v, _, active => if active.testBit v then active ^^^ 2^v else active
  | 1, v, used, active => removeLast (masks v) used active
  | k+2, v, used, active =>
    if (active &&& used) = active then active else
      (neighbors v).foldl (fun left w =>
        if used.testBit w || left == 0 then left else
          sweepRows neighbors masks (k+1) w (used ||| 2^w) left) active



/-- A saturated vertex cannot start a positive-length simple path.
    The neighbor mask includes every outgoing edge, even for a directed row. -/
private theorem fold_saturated (xs : List Nat) (used : Nat)
    (step : Nat → Nat → Nat) (h : ∀ w ∈ xs, used.testBit w = true) (a : Nat) :
    xs.foldl (fun left w => if used.testBit w || left == 0 then left else step left w) a = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons]
    have hw := h w (by simp)
    simp only [hw, Bool.true_or, if_true]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) a

theorem sweepRows_saturated (neighbors : Nat → List Nat) (row : Nat → Nat)
    (covers : ∀ v t, t ∈ neighbors v → (row v).testBit t = true)
    (k v used active : Nat) (full : row v &&& used = row v) :
    sweepRows neighbors row (k+1) v used active = active := by
  have bits (t : Nat) := congrArg (fun n : Nat => n.testBit t) full
  cases k with
  | zero =>
    change removeLast (row v) used active = active
    apply Nat.eq_of_testBit_eq
    intro t
    have ht := bits t
    change ((row v) &&& used).testBit t = _ at ht
    rw [Nat.testBit_and] at ht
    simp only [removeLast, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases hr : (row v).testBit t <;> cases hu : used.testBit t <;> cases active.testBit t <;>
      simp only [hr, hu] at ht ⊢ <;> first | rfl | contradiction
  | succ k =>
    rw [sweepRows]
    split
    · rfl
    · apply fold_saturated
      intro w hw
      have he := covers v w hw
      have ht := bits w
      change ((row v) &&& used).testBit w = _ at ht
      simpa only [Nat.testBit_and, he, Bool.true_and] using ht

end W402.EndpointMasks

#print axioms W402.EndpointMasks.sweepRows_saturated
