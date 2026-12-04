module

public import LinearWheelTile
public import WheelCoverFast

/-! A single recursive occurrence at each doubling keeps the upper certificate's
kernel computation within the same arithmetic cost as the lower pilot. -/

@[expose] public section
namespace W49.UpperLinearMask

open W49.WheelCoverFast (Valid)

def primeMask (start width : ℕ) (r : ℕ × ℕ) : ℕ :=
  W49.LinearWheelTile.repeatWord r.1 (W49.WheelCover.rowBits r.1 r.2 W49.WheelCover.shifts)
    ((width / r.1 + 3).log2 + 1) >>> (start % r.1)

def unionMask (start width : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => primeMask start width r ||| unionMask start width rs

private theorem primeMask_eq (start width : ℕ) (r : ℕ × ℕ) (ok : Valid r) :
    primeMask start width r = W49.WheelCoverFast.rawPrimeMask start width r := by
  unfold primeMask W49.WheelCoverFast.rawPrimeMask
  rw [(W49.LinearWheelTile.repeatWord_eq_tile (W49.LinearWheelTile.row_lt ok.1.pos _ _) _).1]

private theorem unionMask_eq (start width : ℕ) (rs : List (ℕ × ℕ))
    (valid : ∀ r ∈ rs, Valid r) :
    unionMask start width rs = W49.WheelCoverFast.rawUnionMask start width rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail : ∀ a ∈ rs, Valid a := fun a ha => valid a (List.mem_cons_of_mem _ ha)
    simp only [unionMask, W49.WheelCoverFast.rawUnionMask,
      primeMask_eq start width r (valid r List.mem_cons_self), ih tail]

theorem covered {start width : ℕ} (rs : List (ℕ × ℕ)) (valid : ∀ r ∈ rs, Valid r)
    (large : 10000000000000 < 360360*start)
    (mask : unionMask start width rs % 2^width = 2^width-1) :
    ∀ i < width, ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  apply W49.WheelCoverFast.covered rs valid large
  rwa [← unionMask_eq start width rs valid]

#print axioms W49.UpperLinearMask.covered
end W49.UpperLinearMask
