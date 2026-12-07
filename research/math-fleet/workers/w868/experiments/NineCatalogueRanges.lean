module
prelude
public import W868Draft.NineCatalogue

@[expose] public section
namespace W868.NineCatalogue

def RangeFor (P : Nat → Prop) (start length : Nat) : Prop :=
  ∀ i : Fin length, P (start+i.val)

theorem joinRange {P : Nat → Prop} {start left right : Nat}
    (first : RangeFor P start left) (second : RangeFor P (start+left) right) :
    RangeFor P start (left+right) := by
  intro i
  by_cases before : i.val < left
  · exact first ⟨i.val,before⟩
  · have bound : i.val-left < right := by omega
    have same : (start+left)+(i.val-left) = start+i.val := by omega
    simpa only [same] using second ⟨i.val-left,bound⟩

theorem fromRange {P : Nat → Prop} {count : Nat} (cover : RangeFor P 0 count)
    (i : Fin count) : P i.val := by
  simpa only [Nat.zero_add] using cover i

end W868.NineCatalogue

#print axioms W868.NineCatalogue.joinRange
#print axioms W868.NineCatalogue.fromRange
