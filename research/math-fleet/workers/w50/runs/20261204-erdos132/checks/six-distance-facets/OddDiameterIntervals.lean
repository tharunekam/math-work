import Std

namespace Erdos132.OddDiameterIntervals

/-- Two edges with their four endpoints successively ordered strictly within
one turn cannot both be diameters. The vertex indices may wrap periodically. -/
def Separate (k : Nat) (edge : Nat → Nat → Prop) : Prop :=
  ∀ a b c d, a<b → b<c → c<d → d<a+(2*k+1) → edge a b → edge c d → False

/-- Every run of k+1 consecutive vertices contains an edge. -/
def Hits (k : Nat) (edge : Nat → Nat → Prop) : Prop :=
  ∀ s, ∃ i j, s≤i ∧ i<j ∧ j≤s+k ∧ edge i j

/-- A shorter edge leaves k+1 consecutive vertices strictly on its other side. -/
theorem span {k : Nat} {edge : Nat → Nat → Prop} (separate : Separate k edge)
    (hits : Hits k edge) {a b : Nat} (ab : a<b) (present : edge a b) : a+k≤b := by
  by_contra bad
  obtain ⟨c,d,hc,cd,hd,other⟩:=hits (b+1)
  exact separate a b c d ab (by omega) cd (by omega) present other

/-- Within a run of k+1 sites the two outside endpoints are the only possible
edge. Thus every chord of forward step k occurs. -/
theorem all_opposite {k : Nat} {edge : Nat → Nat → Prop} (separate : Separate k edge)
    (hits : Hits k edge) (a : Nat) : edge a (a+k) := by
  obtain ⟨i,j,ai,ij,jk,present⟩:=hits a
  have width:=span separate hits ij present
  have left : i=a := by omega
  have right : j=a+k := by omega
  simpa only [left,right] using present

/-- For symmetric edges on the periodically repeated labels of an odd cycle,
meeting all the consecutive half-windows forces exactly the full step-k cycle. -/
theorem characterized {k : Nat} {edge : Nat → Nat → Prop} (separate : Separate k edge)
    (hits : Hits k edge)
    (reverse : ∀a b, a<b → b<a+(2*k+1) → (edge a b ↔ edge b (a+(2*k+1))))
    {a b : Nat} (ab : a<b) (width : b<a+(2*k+1)) :
    edge a b ↔ b=a+k ∨ b=a+k+1 := by
  constructor
  · intro h
    have f:=span separate hits ab h
    have back: edge b (a+(2*k+1)) := (reverse a b ab width).mp h
    have g:=span separate hits width back
    omega
  · rintro (eq|eq)
    · simpa only [eq] using all_opposite separate hits a
    · apply (reverse a b ab width).mpr
      have size : a+(2*k+1)=b+k := by omega
      simpa only [size] using all_opposite separate hits b

end Erdos132.OddDiameterIntervals
#print axioms Erdos132.OddDiameterIntervals.span
#print axioms Erdos132.OddDiameterIntervals.all_opposite
#print axioms Erdos132.OddDiameterIntervals.characterized
