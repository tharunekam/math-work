prelude
import LocalExtrema
import InPlaceGaps

namespace Rule30GapBudget
open Rule30SharpFlipTransfer (bit)
open Rule30PairSeparation (RuleLaw)

private theorem initially_black (x : Nat→Int→Bool) (a h : Nat) (w : Int)
    (pos:0<h) (on:x a w=true) : fCount x a h w 1=0 := by
  have off : yes (Fresh x a h w)=false := by
    cases b:yes (Fresh x a h w) with
    | false => rfl
    | true =>
      have marked:Fresh x a h w := (yes_iff _).mp b
      have blank:=marked.1 0 pos
      rw [Nat.add_zero] at blank
      exact False.elim (Bool.noConfusion (on.symm.trans blank))
  simp [fCount,sumAt,Rule30WindowSum.total,bit,off]

/-- Between the first and last old black sites use the same interval for
the far budget. At either boundary up to three arrivals may belong to an
initial gap whose opposite endpoint lies outside the laboratory interval. -/
theorem clipped (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (w : Int)
    (large : 90≤s) (old : threshold s≤h) :
    s*fCount x a h w n≤6*s+s*eCount x a h s w n+12*bCount x (a+h) w n := by
  let P:=fun i:Nat=>x a (w+(i:Int))
  by_cases has : ∃i,i<n ∧ P i=true
  · obtain ⟨l,r,lr,rn,bl,br,pre,post⟩:=endpoints P n has
    let d:=r-l
    let tail:=n-(r+1)
    have ld : l+d=r := by dsimp [d];omega
    have endp : w+(l:Int)+(d:Int)=w+(r:Int) := by omega
    have zeroL:=blank_interval x law a h l w pre
    have zeroR:=blank_interval x law a h tail (w+((r+1:Nat):Int)) (by
      intro i hi
      have off:=post (r+1+i) (by omega) (by dsimp [tail] at hi;omega)
      change x a (w+((r+1+i:Nat):Int))=false at off
      rwa [show w+((r+1+i:Nat):Int)=w+((r+1:Nat):Int)+(i:Int) by omega] at off)
    have bnd:=scale s h large old
    have zr:=initially_black x a h (w+(r:Int)) (by dsimp [radius] at bnd;omega) br
    have I:=interior_in_place x law a h s d (w+(l:Int)) large old bl (by rwa [endp])
    have ein:=inside (fun z=>bit (yes (Early x a h s z))) w n l d (by omega)
    change eCount x a h s (w+(l:Int)) d≤eCount x a h s w n at ein
    have bin:=inside (fun z=>bit (x (a+h) z)) w n l d (by omega)
    change bCount x (a+h) (w+(l:Int)) d≤bCount x (a+h) w n at bin
    have eweight:=Nat.mul_le_mul_left s ein
    have f1:=f_append x a h w l d
    have f2:=f_append x a h w r 1
    have f3:=f_append x a h w (r+1) tail
    rw [ld] at f1
    rw [f1,zr,Nat.add_zero] at f2
    rw [show r+1+tail=n by dsimp [tail];omega,f2] at f3
    have left:=Nat.mul_le_mul_left s zeroL
    have right:=Nat.mul_le_mul_left s zeroR
    rw [f3]
    simp only [Nat.mul_add]
    omega
  · have small:=blank_interval x law a h n w (by
      intro i hi
      cases e:x a (w+(i:Int)) with
      | false => rfl
      | true => exact False.elim (has ⟨i,hi,e⟩))
    have bd:=Nat.mul_le_mul_left s small
    omega

/-- The absolute number of unpaid first arrivals in any spatial interval
is uniformly bounded, independently of its width or of the horizon. -/
theorem eight_exceptions (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (w : Int)
    (large : 90≤s) (old : threshold s≤h) :
    s*fCount x a h w n≤60*bCount x (a+h) w n+8*s := by
  let m:=radius s/9
  have bnd:=scale s h large old
  have bound:12*m≤h := bnd.2.2.1
  by_cases long : 2*m+1≤n
  · let k:=n-(2*m+1)
    have len:k+(2*m+1)=n := by dsimp [k];omega
    have f:=f_append x a h w k (2*m+1)
    rw [len] at f
    have tail:=small_count x law a h (2*m+1) (w+(k:Int)) (by omega)
    have drop:=Nat.mul_le_mul_left s tail
    have core:=clipped x law a h s k w large old
    have near:=near_actual x law a h s k w large old
    change s*eCount x a h s w k≤48*bCount x (a+h) (w+1) (k+2*m) at near
    have insideB:=inside (fun z=>bit (x (a+h) z)) w n 1 (k+2*m) (by omega)
    change bCount x (a+h) (w+1) (k+2*m)≤bCount x (a+h) w n at insideB
    have smallB:=Rule30NearSum.prefix_le (fun i:Nat=>bit (x (a+h) (w+(i:Int)))) k n (by omega)
    change bCount x (a+h) w k≤bCount x (a+h) w n at smallB
    rw [f,Nat.mul_add]
    omega
  · have small:=small_count x law a h n w (by omega)
    have cap:=Nat.mul_le_mul_left s small
    omega

end Rule30GapBudget
#print axioms Rule30GapBudget.clipped
#print axioms Rule30GapBudget.eight_exceptions
