import OutcomeCriterion

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W241Bounds

open W40Coloring OrderedRun W241EndpointWitness

private abbrev Three (h : Coloring) (s : Bool) (a b : Point) : Prop :=
  ∃ x, a < x ∧ x < b ∧ h a x b = s

private abbrev Four (h : Coloring) (s : Bool) (a b : Point) : Prop :=
  ∃ x, a < x ∧ ∃ y, x < y ∧ y < b ∧ h a x y = s ∧ h x y b = s

private abbrev Five (h : Coloring) (s : Bool) (a b : Point) : Prop :=
  ∃ x, a < x ∧ ∃ y, x < y ∧ ∃ z, y < z ∧ z < b ∧
    h a x y = s ∧ h x y z = s ∧ h y z b = s

private theorem first_no_four_pair : ∀ a b, ¬ (Four (Extremal.paint colorBits) false a b ∧
    Four (Extremal.paint colorBits) true a b) := by decide +kernel

private theorem second_no_five_three : ∀ a b, ¬ (Five (Extremal.paint fourBits) false a b ∧
    Three (Extremal.paint fourBits) true a b) := by decide +kernel

private theorem atHead {xs : List Point} {a : Point} (hx : xs.head? = some a) :
    entry xs 0 = a :=
  congrArg (fun o : Option Point => o.getD 0) ((List.head?_eq_getElem? (l := xs)).symm.trans hx)

private theorem atLast {xs : List Point} {b : Point} {n : Nat} (len : xs.length = n + 1)
    (hx : xs.getLast? = some b) : entry xs n = b := by
  have e : entry xs (xs.length - 1) = b := congrArg (fun o : Option Point => o.getD 0)
    ((List.getLast?_eq_getElem? (l := xs)).symm.trans hx)
  simpa [len] using e

private theorem toThree {h : Coloring} {s : Bool} {xs : List Point} {a b : Point}
    (len : xs.length = 3) (hd : xs.head? = some a) (tl : xs.getLast? = some b)
    (run : OrderedMonochromatic h s xs) : Three h s a b := by
  have ha := atHead hd
  have hb : entry xs 2 = b := atLast len tl
  refine ⟨entry xs 1, ?_, ?_, ?_⟩
  · simpa only [ha,hb] using run.1 0 1 (by decide) (by omega)
  · simpa only [ha,hb] using run.1 1 2 (by decide) (by omega)
  · simpa only [ha,hb] using run.2 0 1 2 (by decide) (by decide) (by omega)

private theorem toFour {h : Coloring} {s : Bool} {xs : List Point} {a b : Point}
    (len : xs.length = 4) (hd : xs.head? = some a) (tl : xs.getLast? = some b)
    (run : OrderedMonochromatic h s xs) : Four h s a b := by
  have ha := atHead hd
  have hb : entry xs 3 = b := atLast len tl
  refine ⟨entry xs 1, ?_, entry xs 2, ?_, ?_, ?_, ?_⟩
  · simpa only [ha,hb] using run.1 0 1 (by decide) (by omega)
  · simpa only [ha,hb] using run.1 1 2 (by decide) (by omega)
  · simpa only [ha,hb] using run.1 2 3 (by decide) (by omega)
  · simpa only [ha,hb] using run.2 0 1 2 (by decide) (by decide) (by omega)
  · simpa only [ha,hb] using run.2 1 2 3 (by decide) (by decide) (by omega)

private theorem toFive {h : Coloring} {s : Bool} {xs : List Point} {a b : Point}
    (len : xs.length = 5) (hd : xs.head? = some a) (tl : xs.getLast? = some b)
    (run : OrderedMonochromatic h s xs) : Five h s a b := by
  have ha := atHead hd
  have hb : entry xs 4 = b := atLast len tl
  refine ⟨entry xs 1, ?_, entry xs 2, ?_, entry xs 3, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ha,hb] using run.1 0 1 (by decide) (by omega)
  · simpa only [ha,hb] using run.1 1 2 (by decide) (by omega)
  · simpa only [ha,hb] using run.1 2 3 (by decide) (by omega)
  · simpa only [ha,hb] using run.1 3 4 (by decide) (by omega)
  · simpa only [ha,hb] using run.2 0 1 2 (by decide) (by decide) (by omega)
  · simpa only [ha,hb] using run.2 1 2 3 (by decide) (by decide) (by omega)
  · simpa only [ha,hb] using run.2 2 3 4 (by decide) (by decide) (by omega)

theorem first_excludes_four_four (bound : Nat) :
    ¬ Joined (Extremal.paint colorBits) 4 4 bound := by
  rintro ⟨a,b,xs,ys,nx,ny,xh,yh,xt,yt,_,rx,ry⟩
  exact first_no_four_pair a b ⟨toFour nx xh xt rx, toFour ny yh yt ry⟩

theorem second_excludes_five_three (bound : Nat) :
    ¬ Joined (Extremal.paint fourBits) 5 3 bound := by
  rintro ⟨a,b,xs,ys,nx,ny,xh,yh,xt,yt,_,rx,ry⟩
  exact second_no_five_three a b ⟨toFive nx xh xt rx, toThree ny yh yt ry⟩

private theorem relax {h : Coloring} {n m u v : Nat} (le : u ≤ v)
    (j : Joined h n m u) : Joined h n m v := by
  obtain ⟨a,b,xs,ys,nx,ny,xh,yh,xt,yt,span,rx,ry⟩ := j
  exact ⟨a,b,xs,ys,nx,ny,xh,yh,xt,yt,Nat.le_trans span le,rx,ry⟩

/-- The two span thresholds are independently necessary even when the competing
shape is permitted arbitrary span. They are jointly sufficient under the
audited numerical outcome. -/
theorem sharp_H2_shapes_iff_of_outcome
    (bounded : ∀ h : Coloring, Packet h → W40Rules.UnitsHold h h2Units → Outcome h)
    (u v : Nat) :
    (∀ h : Coloring, Extremal.Instance h → Joined h 4 4 u ∨ Joined h 5 3 v) ↔
      11 ≤ u ∧ 12 ≤ v := by
  constructor
  · intro uniform
    constructor
    · rcases uniform _ Extremal.secondInstance with four | five
      · exact fourFour_finset_lower (even_set_of_witness
          (convex_witness_of_joined Extremal.secondInstance.1 (by decide) (by decide) four))
      · exact False.elim (second_excludes_five_three v five)
    · rcases uniform _ Extremal.firstInstance with four | five
      · exact False.elim (first_excludes_four_four u four)
      · exact fiveThree_finset_lower (even_set_of_witness
          (convex_witness_of_joined Extremal.firstInstance.1 (by decide) (by decide) five))
  · rintro ⟨hu,hv⟩ h ⟨packet,signs,noFive,_,noSix⟩
    rcases joined_of_outcome packet noFive noSix (bounded h packet (units_of_H2_signs signs)) with four | five
    · exact Or.inl (relax hu four)
    · exact Or.inr (relax hv five)

#print axioms first_excludes_four_four
#print axioms second_excludes_five_three
#print axioms sharp_H2_shapes_iff_of_outcome

end W241Bounds
