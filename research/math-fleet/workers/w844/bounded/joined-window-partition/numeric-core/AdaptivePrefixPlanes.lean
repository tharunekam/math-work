module
public import PrefixPlaneSums

@[expose] public section
namespace W844.PrefixPlaneSums

/-- Use the original rank function directly when the bound or list length does
not justify building planes. -/
def accelerated (chunk : Nat → Nat → Nat) (mask width : Nat) (stops : List Nat) : Nat :=
  if 24 ≤ stops.length ∧ stops.all (fun q => decide (q ≤ width)) then
    value (fun p => chunk (mask &&& p) width) (planes stops)
  else (stops.map (chunk mask)).sum

theorem value_ext (planes : List Nat) (f g : Nat → Nat) (same : ∀ p, f p = g p) :
    value f planes = value g planes := by
  induction planes with
  | nil => rfl
  | cons p ps ih => simp [value, same p, ih]

theorem accelerated_correct (chunk : Nat → Nat → Nat) (mask width : Nat) (stops : List Nat)
    (spec : ∀ m q, q ≤ width → chunk m q = rank m q) :
    accelerated chunk mask width stops = (stops.map (chunk mask)).sum := by
  unfold accelerated
  split
  · rename_i ok
    rw [value_ext _ _ (fun p => rank (mask &&& p) width) (fun p => spec _ _ (Nat.le_refl _)),
      prefix_sum]
    congr 1
    apply List.map_congr_left
    intro q member
    have small : q ≤ width := of_decide_eq_true ((List.all_eq_true.mp ok.2) q member)
    simp [Nat.min_eq_right small, spec _ _ small]
  · rfl

theorem signed_correct (chunk : Nat → Nat → Nat) (mask width : Nat) (whole : Int)
    (positive negative : List Nat) (spec : ∀ m q, q ≤ width → chunk m q = rank m q) :
    whole * (chunk mask width : Int) + accelerated chunk mask width positive -
      accelerated chunk mask width negative =
    whole * (chunk mask width : Int) + ((positive.map (chunk mask)).sum : Nat) -
      ((negative.map (chunk mask)).sum : Nat) := by
  rw [accelerated_correct _ _ _ _ spec, accelerated_correct _ _ _ _ spec]

end W844.PrefixPlaneSums
#print axioms W844.PrefixPlaneSums.signed_correct
