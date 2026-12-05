prelude
import BinaryAntipodal

namespace Erdos77Antipodal

open Erdos77Binary

private theorem recover_bit (p q r s x : Bool)
    (h : ((p ^^ q) ^^ x)=((r ^^ s) ^^ x)) : s = (q ^^ (p ^^ r)) := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases x <;> simp_all

/-- A homogeneous edge coloring fixes every sheet relative to the sheet above any one anchor. -/
theorem sheets_relative_to_anchor {I : Type} (n : Nat) (a : I) (x : I → Cube n)
    (d e : I → Bool) (c : Bool)
    (hd : ∀ i j, i≠j → shade n (d i,x i) (d j,x j)=c)
    (he : ∀ i j, i≠j → shade n (e i,x i) (e j,x j)=c) :
    ∀ i, e i=(d i ^^ (d a ^^ e a)) := by
  intro i
  by_cases h : a=i
  · subst i
    cases d a <;> cases e a <;> rfl
  · exact recover_bit _ _ _ _ _ ((hd a i h).trans (he a i h).symm)

private theorem sheet_over_origin {n : Nat} {b : Bool} {x : Cube n}
    (hx : x=origin n) (h : (b,x)≠origin (n+1)) : b=true := by
  subst x
  cases b with
  | false => exact False.elim (h rfl)
  | true => rfl

/-- Over any family containing the zero tail, exactly one of the two possible global sheet choices
can realize a given homogeneous coloring after puncturing. -/
theorem surviving_lift_unique_at_zero {I : Type} (n : Nat) (z : I) (x : I → Cube n)
    (hz : x z=origin n) (d e : I → Bool) (c : Bool)
    (sd : ∀ i, (d i,x i)≠origin (n+1)) (se : ∀ i, (e i,x i)≠origin (n+1))
    (hd : ∀ i j, i≠j → shade n (d i,x i) (d j,x j)=c)
    (he : ∀ i j, i≠j → shade n (e i,x i) (e j,x j)=c) : d=e := by
  funext i
  have eq := sheets_relative_to_anchor n z x d e c hd he i
  rw [sheet_over_origin hz (sd z),sheet_over_origin hz (se z)] at eq
  cases h : d i <;> simpa [h] using eq.symm

end Erdos77Antipodal

#print axioms Erdos77Antipodal.sheets_relative_to_anchor
#print axioms Erdos77Antipodal.surviving_lift_unique_at_zero
