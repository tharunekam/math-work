import CanonicalBridge

namespace Erdos142Interval90.PositiveFamilies

/-- An initial term and positive common difference, using the one-based physical coordinates. -/
structure Row where
  a : Nat
  d : Nat

def Row.check (r : Row) (target : Nat) (anchor : List Nat) : Bool :=
  decide (0 < r.d ∧
    (r.a = target ∨ r.a ∈ anchor) ∧
    (r.a + r.d = target ∨ r.a + r.d ∈ anchor) ∧
    (r.a + 2*r.d = target ∨ r.a + 2*r.d ∈ anchor) ∧
    (r.a + 3*r.d = target ∨ r.a + 3*r.d ∈ anchor))

def covered (anchor support : List Nat) (rows : Array Row) : Bool :=
  (List.range 90).all fun i =>
    decide (i+1 ∈ support) || (rows[i]?.getD ⟨0,0⟩).check (i+1) anchor

def NoFour (T : Finset Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a ∈ T → a+d ∈ T → a+2*d ∈ T → a+3*d ∈ T → False

theorem noFour_of_canonical {T : Finset Nat} (h : (T : Set Nat).IsAPOfLengthFree 4) : NoFour T := by
  intro a d hd p0 p1 p2 p3
  apply FourAP90.no_terms (k := 4) (a := a) (d := d) h (by decide) hd
  intro i hi
  change i < (4 : Nat) at hi
  have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · simpa using p0
  · simpa using p1
  · exact p2
  · exact p3

theorem subset_of_covered {anchor support : List Nat} {rows : Array Row} {T : Finset Nat}
    (check : covered anchor support rows = true)
    (rangeT : T ⊆ Finset.Icc 1 90) (free : NoFour T)
    (retain : ∀ x ∈ anchor, x ∈ T) : T ⊆ support.toFinset := by
  intro x hx
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (rangeT hx)
  have index : x-1 ∈ List.range 90 := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp check (x-1) index
  have shape : x-1+1=x := by omega
  rcases Bool.or_eq_true_iff.mp row with inside | blocked
  · rw [shape] at inside
    exact List.mem_toFinset.mpr (of_decide_eq_true inside)
  · let r := rows[x-1]?.getD ⟨0,0⟩
    change r.check (x-1+1) anchor = true at blocked
    rw [shape] at blocked
    obtain ⟨pos,p0,p1,p2,p3⟩ := of_decide_eq_true blocked
    have selected (z : Nat) (h : z=x ∨ z ∈ anchor) : z ∈ T := by
      rcases h with h | h
      · simpa only [h] using hx
      · exact retain z h
    exact False.elim (free r.a r.d pos (selected _ p0) (selected _ p1)
      (selected _ p2) (selected _ p3))

theorem upper_of_covered {anchor support : List Nat} {rows : Array Row} {T : Finset Nat}
    (check : covered anchor support rows = true) (size : support.toFinset.card=40)
    (rangeT : T ⊆ Finset.Icc 1 90) (free : NoFour T)
    (retain : ∀ x ∈ anchor, x ∈ T) : T.card ≤ 40 :=
  (Finset.card_le_card (subset_of_covered check rangeT free retain)).trans_eq size

structure Family where
  anchor : List Nat
  support : List Nat
  rows : Array Row

def Family.checked (f : Family) : Bool :=
  covered f.anchor f.support f.rows && decide (f.support.toFinset.card = 40)

theorem Family.upper {f : Family} {T : Finset Nat} (h : f.checked = true)
    (rangeT : T ⊆ Finset.Icc 1 90) (free : NoFour T)
    (retain : ∀ x ∈ f.anchor, x ∈ T) : T.card ≤ 40 := by
  obtain ⟨geo,cardinality⟩ := Bool.and_eq_true_iff.mp h
  exact upper_of_covered geo (of_decide_eq_true cardinality) rangeT free retain

theorem family_in_group {fs : List Family} (checked : fs.all Family.checked = true)
    {f : Family} (member : f ∈ fs) {T : Finset Nat} (rangeT : T ⊆ Finset.Icc 1 90)
    (free : NoFour T) (retain : ∀ x ∈ f.anchor, x ∈ T) : T.card ≤ 40 :=
  f.upper (List.all_eq_true.mp checked _ member) rangeT free retain

end Erdos142Interval90.PositiveFamilies
