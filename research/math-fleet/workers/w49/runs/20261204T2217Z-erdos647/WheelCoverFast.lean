module

public import WheelCover

/-! Arithmetic cover evaluation with separately checked prime certificates. -/

@[expose] public section

namespace W49.WheelCoverFast

def Valid (rule : ℕ × ℕ) : Prop :=
  rule.1.Prime ∧ rule.1 ≤ 16381 ∧ Nat.Coprime 360360 rule.1

/-- The residue mask needs only the arithmetic data in the rule. -/
def rawPrimeMask (start width : ℕ) (rule : ℕ × ℕ) : ℕ :=
  let p := rule.1
  W49.WheelCover.tile p (W49.WheelCover.rowBits p rule.2 W49.WheelCover.shifts)
    ((width / p + 3).log2 + 1) >>> (start % p)

def rawUnionMask (start width : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | rule :: rules => rawPrimeMask start width rule ||| rawUnionMask start width rules

private theorem rawPrimeMask_eq (start width : ℕ) (rule : ℕ × ℕ) (ok : Valid rule) :
    rawPrimeMask start width rule = W49.WheelCover.primeMask start width rule := by
  unfold Valid at ok
  simp only [rawPrimeMask, W49.WheelCover.primeMask, if_pos ok]

theorem rawUnionMask_eq (start width : ℕ) (rules : List (ℕ × ℕ)) :
    (∀ r ∈ rules, Valid r) →
      rawUnionMask start width rules = W49.WheelCover.unionMask start width rules := by
  induction rules with
  | nil => intro _; rfl
  | cons r rs ih =>
    intro valid
    have head := valid r List.mem_cons_self
    have tail : ∀ a ∈ rs, Valid a := fun a ha => valid a (List.mem_cons_of_mem _ ha)
    simp only [rawUnionMask, W49.WheelCover.unionMask, rawPrimeMask_eq start width r head, ih tail]

theorem covered {start width : ℕ} (rules : List (ℕ × ℕ))
    (valid : ∀ r ∈ rules, Valid r) (large : 10000000000000 < 360360*start)
    (mask : rawUnionMask start width rules % 2^width = 2^width-1) :
    ∀ i < width, ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  apply W49.WheelCover.covered rules large
  rwa [← rawUnionMask_eq start width rules valid]

#print axioms W49.WheelCoverFast.rawUnionMask_eq
#print axioms W49.WheelCoverFast.covered

end W49.WheelCoverFast
