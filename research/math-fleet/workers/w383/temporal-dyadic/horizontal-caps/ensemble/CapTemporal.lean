prelude
import CapFront
import CapDepth

namespace Rule30CapTemporal
open Rule30BlackWitness (Orbit Law)
open Rule30HorizontalCaps (Cap)
open Rule30CapFront (evolve agree_right)

private theorem cancel_right (l r s : Bool) (h : (l ^^ s)=(r ^^ s)) : l=r := by
  cases l <;> cases r <;> cases s <;> first | rfl | exact Bool.noConfusion h

/-- The outermost right-going discrepancy cannot be erased. -/
theorem discrepancy (x y : Orbit) (hx : Law x) (hy : Law y) (a b : Nat) (r : Int)
    (start : x a r≠y b r) (right : ∀z : Int,r<z → x a z=y b z) (n : Nat) :
    x (a+n) (r+(n:Int))≠y (b+n) (r+(n:Int)) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    have init (z:Int) (lo:r+1≤z) : x a z=y b (z-0):=by
      simpa only [Int.sub_zero] using right z (by omega)
    have same (z:Int) (lo:r+1+(n:Int)≤z) : x (a+n) z=y (b+n) z:=by
      simpa only [Int.sub_zero] using agree_right x y hx hy a b (r+1) 0 init n z lo
    intro eq
    rw [Nat.add_succ,Nat.add_succ,hx,hy,
      show r+((n+1:Nat):Int)-1=r+(n:Int) by omega,
      same (r+((n+1:Nat):Int)) (by omega),
      same (r+((n+1:Nat):Int)+1) (by omega)] at eq
    exact ih (cancel_right _ _ _ eq)

/-- The nonnegative initial half and the next n center observations recover
the n immediately preceding negative cells, without any probability hypothesis. -/
theorem recover (x y : Orbit) (hx : Law x) (hy : Law y) (a b : Nat)
    (right : ∀z : Int,0≤z → x a z=y b z) (n : Nat)
    (trace : ∀i : Nat,i≤n → x (a+i) 0=y (b+i) 0) :
    ∀z : Int,-(n:Int)≤z → x a z=y b z := by
  induction n with
  | zero =>
    intro z lo
    exact right z (by omega)
  | succ n ih =>
    intro z lo
    have old:=ih (fun i hi=>trace i (by omega))
    by_cases above:-(n:Int)≤z
    · exact old z above
    · apply Classical.byContradiction
      intro diff
      have h:=discrepancy x y hx hy a b z diff
        (fun w zw=>old w (by omega)) (n+1)
      rw [show z+((n+1:Nat):Int)=0 by omega] at h
      exact h (trace (n+1) (Nat.le_refl _))

def RightCap (x : Orbit) (a h : Nat) : Prop :=
  (∀i : Int,0≤i → i≤(h:Int)-1 → x a i=true) ∧
    (x a (h:Int) || x a ((h:Int)+1))=true

private theorem cap_future (x : Orbit) (law : Law x) (a h j : Nat)
    (cap : Cap x a 0 h) (bound : j≤h) : x (a+j+1) 0=false := by
  have small := Rule30CapDepth.smaller x a 0 j h bound cap
  have white : Rule30HorizontalCaps.White x (a+j+1) 0 0 :=
    (Rule30HorizontalCaps.alternatives x law (a+j+1) 0 0).2
      (Or.inr ⟨a,j,rfl,by simpa only [Nat.zero_add] using small⟩)
  exact white 0 (by omega) (by omega)

/-- The cap height is one more than its Lean radius h. The right half at a
and the next h+1 center samples suffice to test the cap. -/
theorem iff_right_and_future (x : Orbit) (law : Law x) (a h : Nat) :
    Cap x a 0 h ↔ RightCap x a h ∧ ∀j : Nat,j≤h → x (a+j+1) 0=false := by
  constructor
  · intro cap
    have core (i:Int) (lo:0≤i) (hi:i≤(h:Int)-1) : x a i=true :=
      cap.1 i (by omega) (by omega)
    refine ⟨⟨core,?_⟩,fun j hj=>cap_future x law a h j cap hj⟩
    simpa only [Int.zero_add] using cap.2
  · rintro ⟨good,obs⟩
    let row:=fun z:Int=>if z<0 then true else x a z
    let y:=evolve row
    have hy : Law y:=by intro t z; rfl
    have right (z:Int) (lo:0≤z) : x a z=y 0 z:=by
      change x a z=(if z<0 then true else x a z)
      rw [if_neg (by omega)]
    have ref : Cap y 0 0 h:=by
      constructor
      · intro i lo hi
        by_cases neg:i<0
        · change (if i<0 then true else x a i)=true
          rw [if_pos neg]
        · rw [←right i (by omega)]
          exact good.1 i (by omega) (by omega)
      · simp only [Int.zero_add]
        rw [←right (h:Int) (by omega),←right ((h:Int)+1) (by omega)]
        exact good.2
    have trace (i:Nat) (lim:i≤h+1) : x (a+i) 0=y (0+i) 0:=by
      cases i with
      | zero => simpa using right 0 (by omega)
      | succ j =>
        have xi:=obs j (by omega)
        have yi:=cap_future y hy 0 h j ref (by omega)
        simpa only [Nat.add_succ,Nat.zero_add] using xi.trans yi.symm
    have moved:=recover x y law hy a 0 right (h+1) trace
    refine ⟨fun i lo hi=>(moved i (by omega)).trans (ref.1 i lo hi),?_⟩
    simpa only [Int.zero_add] using good.2

end Rule30CapTemporal
#print axioms Rule30CapTemporal.discrepancy
#print axioms Rule30CapTemporal.recover
#print axioms Rule30CapTemporal.iff_right_and_future
