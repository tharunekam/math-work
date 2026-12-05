module
prelude
public import ListTripleBridge
@[expose] public section

namespace Erdos41.PositiveGapPadding

private theorem three_support {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀ s, s ∈ [a,b,c] → P s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> assumption

/-- Two proper signed one-gap outputs coincide only by keeping the negative
entry and permuting the two positive entries. -/
theorem proper_padding {P : Nat → Prop} (hP : Erdos41.ListTripleBridge.Unique P)
    {x y z u v w : Nat} (hx : P x) (hy : P y) (hz : P z)
    (hu : P u) (hv : P v) (hw : P w)
    (xy : x ≠ y) (zy : z ≠ y) (eqSum : x+z+v=u+w+y) :
    y=v ∧ ((x=u ∧ z=w) ∨ (x=w ∧ z=u)) := by
  have p : ([x,z,v] : List Nat).Perm [u,w,y] :=
    hP _ _ (three_support hx hz hv) (three_support hu hw hy) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have yem : y ∈ ([x,z,v] : List Nat) :=
    p.mem_iff.mpr (.tail _ (.tail _ (.head _)))
  have xem : x ∈ ([u,w,y] : List Nat) := p.mem_iff.mp (.head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at yem xem
  omega

/-- With two positive gaps, the swapped numerator vertices are both greater
than the negative vertex. If both anchors lie in an initial segment, all
three vertices in a genuine duplicate lie in it as well. -/
theorem duplicate_in_prefix {P : Nat → Prop} (hP : Erdos41.ListTripleBridge.Unique P)
    {x y z u v w bound : Nat} (hx : P x) (hy : P y) (hz : P z)
    (hu : P u) (hv : P v) (hw : P w)
    (old : y<x) (newGap : v<u) (zy : z ≠ y)
    (different : x ≠ u) (anchor : z≤bound) (otherAnchor : w≤bound)
    (eqSum : x+z+v=u+w+y) :
    y=v ∧ x=w ∧ z=u ∧ y<x ∧ y<z ∧ x≤bound ∧ z≤bound ∧ x≠z := by
  have p := proper_padding hP hx hy hz hu hv hw (by omega) zy eqSum
  omega

/-- Final exact integer multiplications in the independent 500000- and
175000-rank finite certificates. -/
theorem half_million_numeric :
    (6460766799633574947387 : Nat)*38701376000000 >
      16*15529427924349905094552328775000000 := by decide

theorem one_seventy_five_thousand_numeric :
    (27331673557624624771394 : Nat)*1395403637184 >
      144*264773524960047190940003220443968 := by decide

end Erdos41.PositiveGapPadding

#print axioms Erdos41.PositiveGapPadding.proper_padding
#print axioms Erdos41.PositiveGapPadding.duplicate_in_prefix
#print axioms Erdos41.PositiveGapPadding.half_million_numeric
#print axioms Erdos41.PositiveGapPadding.one_seventy_five_thousand_numeric
