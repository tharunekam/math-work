module
prelude
public import MixedShellB3

@[expose] public section
namespace Erdos41.GapTranslateFibres
open MixedShellCharge ListTripleBridge

/-- A positive gap translated from a site returns to the row exactly at its original lower endpoint. -/
theorem hits {P : Nat → Prop} (b3 : Unique P) {x u d : Nat}
    (xa : P x) (ua : P u) (va : P (u+d)) (pos : 0 < d) : P (x+d) ↔ x = u := by
  constructor
  · intro lands
    cases decEq x u with
    | isTrue same => exact same
    | isFalse diff =>
      have recovered := ProperPairShadow.signed_injective b3 xa va lands xa ua xa
        (Ne.symm diff) (by omega) (by omega)
      exact recovered.1.symm
  · rintro rfl
    exact va

/-- Different proper incidences can agree only by interchanging two upper sites at the same origin. -/
theorem collision {P : Nat → Prop} (b3 : Unique P) {x y u w d g : Nat}
    (xa : P x) (ya : P y) (ua : P u) (wa : P w) (va : P (u+d)) (ha : P (w+g))
    (dx : 0 < d) (dg : 0 < g) (first : x ≠ u) (second : y ≠ w) :
    x+d = y+g ↔ u=w ∧ ((x=y ∧ d=g) ∨ (x=w+g ∧ y=u+d)) := by
  constructor
  · intro eq
    let r : Record Unit := ⟨(),x,u+d,u⟩
    let s : Record Unit := ⟨(),y,w+g,w⟩
    have sites : Sites P [r,s] := by
      intro t mem
      rcases List.mem_cons.mp mem with equal | tail
      · subst t
        exact ⟨xa,va,ua,first.symm,by change u ≠ u+d; omega⟩
      · have equal := List.mem_singleton.mp tail
        subst t
        exact ⟨ya,ha,wa,second.symm,by change w ≠ w+g; omega⟩
    have readout := b3_recover b3 sites r (by simp) s (by simp) (by
      change ((x+(u+d) : Nat) : Int)-u = ((y+(w+g) : Nat) : Int)-w
      omega)
    change u=w ∧ ((x=y ∧ u+d=w+g) ∨ (x=w+g ∧ u+d=y)) at readout
    refine ⟨readout.1,?_⟩
    rcases readout.2 with same | swap
    · exact Or.inl ⟨same.1,by omega⟩
    · exact Or.inr ⟨swap.1,swap.2.symm⟩
  · rintro ⟨same,ordered | swapped⟩ <;> omega

end Erdos41.GapTranslateFibres
#print axioms Erdos41.GapTranslateFibres.hits
#print axioms Erdos41.GapTranslateFibres.collision
