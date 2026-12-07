prelude
import FrontTail
import SpareFar

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (sumAt bCount fCount reach threshold)
open Rule30SharpFlipTransfer (bit)

/-- A laboratory interval containing just the safe census suffix of a
long original gap still sees all s−e guaranteed unreserved black sites. -/
theorem visible_suffix (x:Nat→Int→Bool) (law:RuleLaw x) (a h s g e n:Nat) (c w:Int)
    (large:90≤s) (age:threshold s≤h) (long:2*(h-r s+1)≤g)
    (left:x a c=true) (right:x a (c+(g:Int))=true)
    (clear:∀z:Int,c<z→z<c+(g:Int)→x a z=false)
    (covers:2*h<g+e) (eh:e≤reach s)
    (lo:w≤c+(g:Int)-(h:Int)+(e:Int)) (hi:c+(g:Int)-(h:Int)+(reach s:Int)≤w+(n:Int)) :
    s≤e+sumAt (fun z=>bit (spare x a h s z)) w n := by
  let d:=c+(g:Int)
  let v:=d-(h:Int)+(e:Int)
  let width:=reach s-e
  let S:=fun z=>bit (spare x a h s z)
  have marks:=Rule30Leading.tail_census x law a h s e d right
    (fun z zl zr=>clear z (by dsimp [d] at *;omega) zr) age
  rw [Rule30GapBudget.tally_total] at marks
  have form:s≤e+bCount x (a+h) v width := by
    have eq : (fun j:Nat=>bit (x (a+h) (d-(h:Int)+((e+j:Nat):Int)))) =
              (fun j:Nat=>bit (x (a+h) (v+(j:Int)))) := by
      funext i
      rw [show d-(h:Int)+((e+i:Nat):Int)=v+(i:Int) by dsimp [v];omega]
    change s≤e+Rule30WindowSum.total (fun j:Nat=>bit (x (a+h) (d-(h:Int)+((e+j:Nat):Int)))) width at marks
    change s≤e+Rule30WindowSum.total (fun j:Nat=>bit (x (a+h) (v+(j:Int)))) width
    rw [eq] at marks
    exact marks
  have transfer (u:Nat) (small:u≤width) : bCount x (a+h) v u=sumAt S v u := by
    induction u with
    | zero=>rfl
    | succ i ih=>
      change bCount x (a+h) v i+bit (x (a+h) (v+(i:Int)))=sumAt S v i+bit (spare x a h s (v+(i:Int)))
      rw [ih (by omega)]
      have no:=unreserved x law a h s g c large age long left right clear (e+i) (by dsimp [width] at small;omega)
      rw [show c+(g:Int)-(h:Int)+((e+i:Nat):Int)=v+(i:Int) by dsimp [v,d];omega] at no
      have off:Rule30GapBudget.yes (Reserved x a h s (v+(i:Int)))=false := by
        cases q:Rule30GapBudget.yes (Reserved x a h s (v+(i:Int))) with
        | false=>rfl
        | true=>exact False.elim (no ((Rule30GapBudget.yes_iff _).mp q))
      simp [spare,off]
  rw [transfer width (Nat.le_refl _)] at form
  let start:=(v-w).toNat
  have fits:start+width≤n := by dsimp [start,v,d,width] at *;omega
  have subset:=Rule30GapBudget.inside S w n start width fits
  rw [show w+(start:Int)=v by dsimp [start,v,d] at *;omega] at subset
  exact Nat.le_trans form (Nat.add_le_add_left subset e)

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.visible_suffix
