import RayPolicyKernel

namespace VegaRayPolicies
noncomputable section

/-- Follow the choices of an arbitrary full set, always omitting the pivot. -/
def follow (pivot : Nat) (full : Nat → Bool) : Nat → Nat → Counts → Counts
  | 0, _, s => s
  | i+1, mask, s =>
    match Nat.beq i pivot, full i with
    | false, true => follow pivot full i (mask+Nat.pow 2 i) (insert s pivot i mask)
    | _, _ => follow pivot full i mask s

private theorem left_true {a b : Bool} (h : VegaC00Primitive.both a b = true) : a = true := by
  cases a <;> simp_all [VegaC00Primitive.both]

private theorem right_true {a b : Bool} (h : VegaC00Primitive.both a b = true) : b = true := by
  cases a <;> simp_all [VegaC00Primitive.both]

/-- A successful binary recursion certifies every Boolean choice of a full set. -/
theorem covers (pivot : Nat) (full : Nat → Bool) (n mask : Nat) (s : Counts)
    (h : walk pivot n mask s = true) : leaf (follow pivot full n mask s) pivot = true := by
  induction n generalizing mask s with
  | zero => exact h
  | succ n ih =>
    cases hskip : Nat.beq n pivot with
    | true =>
      have pass : walk pivot n mask s = true := by simpa [walk,hskip] using h
      cases hf : full n <;> simpa [follow,hskip,hf] using ih mask s pass
    | false =>
      have pass : VegaC00Primitive.both (walk pivot n mask s)
          (walk pivot n (mask+Nat.pow 2 n) (insert s pivot n mask)) = true := by
        simpa [walk,hskip] using h
      cases hf : full n with
      | false => simpa [follow,hskip,hf] using ih mask s (left_true pass)
      | true => simpa [follow,hskip,hf] using
          ih (mask+Nat.pow 2 n) (insert s pivot n mask) (right_true pass)

theorem every_full_set (pivot : Nat) (full : Nat → Bool) (h : verify pivot = true) :
    leaf (follow pivot full 13 0 empty) pivot = true := covers pivot full 13 0 empty h

end
end VegaRayPolicies
#print axioms VegaRayPolicies.every_full_set
