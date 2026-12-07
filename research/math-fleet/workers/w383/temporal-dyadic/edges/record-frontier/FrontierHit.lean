prelude
import CenterGap

namespace Rule30FrontierHit
open Rule30DyadicAnd (Orbit Law Seed)
open Rule30UniformRays (ray spec)
open Rule30FirstDifference (cell)

private theorem leading (x : Orbit) (law : Law x) (p : Nat) (l b : Int)
    (bit : x p l=true) (white : ∀z,l<z → z≤b → x p z=false) (s : Nat)
    (room : l+2*(s:Int)≤b) :
    x (p+s) (l+(s:Int))=true ∧
      ∀z,l+(s:Int)<z → z≤b-(s:Int) → x (p+s) z=false := by
  induction s with
  | zero => simpa using And.intro bit white
  | succ s ih =>
    have old:=ih (by omega)
    constructor
    · rw [Nat.add_succ,law,
        show l+((s+1:Nat):Int)-1=l+(s:Int) by omega,
        old.1,old.2 _ (by omega) (by omega),old.2 _ (by omega) (by omega)]
      rfl
    · intro z lo hi
      rw [Nat.add_succ,law,old.2 _ (by omega) (by omega),
        old.2 _ (by omega) (by omega),old.2 _ (by omega) (by omega)]
      rfl

theorem strict_width (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat) :
    ray x seed law r<2*2^r := by
  let p:=2^r
  let e:=ray x seed law r
  have pos:0<p:=Nat.two_pow_pos r
  change e<2*p
  apply Classical.byContradiction
  intro bad
  have gap:=Rule30CenterGap.gap_row x seed law r (-(p:Int)+1)
  change (p:Int)-(e:Int)< -(p:Int)+1 → -(p:Int)+1<(p:Int) → _ at gap
  have a:=gap (by omega) (by omega)
  have b:=(Rule30InteriorCenter.inner_edges x seed law p).1
  rw [decide_eq_true pos] at b
  exact Bool.noConfusion (a.symm.trans b)

private theorem ray_black (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat) :
    x (2^r) (((2^r:Nat):Int)-(ray x seed law r:Int))=true := by
  let e:=ray x seed law r
  have pos:0<e:=(spec x seed law r).1
  have a:=Rule30UniformRays.anti x seed law r 0
  have old:cell x e 0=false:=by
    unfold cell
    rw [seed,decide_eq_false (by omega)]
  change cell x e (0+2^r)= !cell x e 0 at a
  rw [Nat.zero_add,old] at a
  exact a

/-- Whenever a dyadic prefix returns past the stationary center, the first black
center value at or after that dyadic time occurs exactly at the record offset. -/
theorem next_black (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat)
    (inside : 2^r≤ray x seed law r) :
    x (ray x seed law r) 0=true ∧
      ∀t,2^r≤t → t<ray x seed law r → x t 0=false := by
  let p:=2^r
  let e:=ray x seed law r
  have width : e<2*p:=strict_width x seed law r
  have size : p≤e:=inside
  have old:x p ((p:Int)-(e:Int))=true:=ray_black x seed law r
  have clear (z : Int) (lo:(p:Int)-(e:Int)<z) (hi:z≤(p:Int)-1) : x p z=false:=
    Rule30CenterGap.gap_row x seed law r z lo (by omega)
  have a:=(leading x law p ((p:Int)-(e:Int)) ((p:Int)-1) old clear (e-p) (by omega)).1
  rw [show p+(e-p)=e by omega,show (p:Int)-(e:Int)+((e-p:Nat):Int)=0 by omega] at a
  refine ⟨a,?_⟩
  intro t lo hi
  have z:=Rule30CenterGap.stationary_white x seed law r (t-p) (by change p+(t-p)<e; omega)
  change x (p+(t-p)) 0=false at z
  rwa [show p+(t-p)=t by omega] at z

end Rule30FrontierHit
#print axioms Rule30FrontierHit.strict_width
#print axioms Rule30FrontierHit.next_black
