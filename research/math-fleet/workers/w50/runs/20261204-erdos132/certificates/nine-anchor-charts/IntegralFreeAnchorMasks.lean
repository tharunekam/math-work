import IntegralAnchorMasks

namespace Erdos132.IntegralAnchor

def Datum.freeAnchors (d : Datum) : Bool :=
  (d.charts.all fun c => checkColumns d c) &&
  (List.range 512).all fun m =>
    ((List.range 9).countP m.testBit < 9-2*(7-d.lengths.length)) ||
    d.charts.any (fun c => containsPins m c.pins)

theorem anchors_of_free {d : Datum} (h : d.freeAnchors=true) : d.anchors=true := by
  obtain ⟨first,rows⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨first,List.all_eq_true.mpr ?_⟩
  intro m hm
  rcases Bool.or_eq_true.mp (List.all_eq_true.mp rows m hm) with small | found
  · apply Bool.or_eq_true.mpr
    left
    have less := of_decide_eq_true small
    exact decide_eq_true (by omega)
  · exact Bool.or_eq_true.mpr (.inr found)

theorem free_anchors_capture {d : Datum} (checked : d.freeAnchors=true) (f : Nat → Bool)
    (large : 9-2*(7-d.lengths.length)≤(List.range 9).countP f) :
    ∃ c∈d.charts,(c.pins.1<9 ∧ f c.pins.1=true) ∧
      (c.pins.2.1<9 ∧ f c.pins.2.1=true) ∧ (c.pins.2.2<9 ∧ f c.pins.2.2=true) := by
  let m := supportMask 9 f
  have bound : m<512 := mask_bound 9 f
  have count : (List.range 9).countP m.testBit=(List.range 9).countP f := by
    apply List.countP_congr
    intro i hi
    have small := List.mem_range.mp hi
    simp [m,read_mask,small]
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 m (List.mem_range.mpr bound)
  rw [Bool.or_eq_true] at row
  have choose := row.resolve_left (fun lo => by
    have lt := of_decide_eq_true lo
    omega)
  obtain ⟨c,mem,bits⟩ := List.any_eq_true.mp choose
  have hit (i : Nat) (h : m.testBit i=true) : i<9 ∧ f i=true := by
    simpa [m,read_mask] using h
  obtain ⟨ab,cc⟩ := Bool.and_eq_true_iff.mp bits
  obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨c,mem,hit _ aa,hit _ bb,hit _ cc⟩

end Erdos132.IntegralAnchor

#print axioms Erdos132.IntegralAnchor.anchors_of_free
#print axioms Erdos132.IntegralAnchor.free_anchors_capture
