prelude
import LocalExtrema
import NineteenRows
import GapShapes

namespace Rule30DisjointCharges
open Rule30GapBudget (Fresh fCount bCount yes yes_iff sumAt threshold scale radius endpoints inside f_append small_count)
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
the far budget. At either boundary up to two arrivals may belong to an
initial gap whose opposite endpoint lies outside the laboratory interval. -/
theorem clipped_nineteen (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (w : Int)
    (large : 90≤s) (old : threshold s≤h) :
    s*fCount x a h w n≤4*s+s*earlyCount x a h s w n+19*sumAt (fun z=>bit (spare x a h s z)) w n := by
  let P:=fun i:Nat=>x a (w+(i:Int))
  by_cases has : ∃i,i<n ∧ P i=true
  · obtain ⟨l,r,lr,rn,bl,br,pre,post⟩:=endpoints P n has
    let d:=r-l
    let tail:=n-(r+1)
    have ld : l+d=r := by dsimp [d];omega
    have endp : w+(l:Int)+(d:Int)=w+(r:Int) := by omega
    have zeroL:=Rule30GapBudget.at_most_two x law a h l w pre
    have zeroR:=Rule30GapBudget.at_most_two x law a h tail (w+((r+1:Nat):Int)) (by
      intro i hi
      have off:=post (r+1+i) (by omega) (by dsimp [tail] at hi;omega)
      change x a (w+((r+1+i:Nat):Int))=false at off
      rwa [show w+((r+1+i:Nat):Int)=w+((r+1:Nat):Int)+(i:Int) by omega] at off)
    have bnd:=scale s h large old
    have zr:=initially_black x a h (w+(r:Int)) (by dsimp [radius] at bnd;omega) br
    have I:=interior x law a h s d (w+(l:Int)) large old bl (by rwa [endp])
    have ein:=inside (fun z=>bit (yes (Rule30ArrivalSeparation.WithSlack x a h (Rule30DisjointCharges.r s) z))) w n l d (by omega)
    change earlyCount x a h s (w+(l:Int)) d≤earlyCount x a h s w n at ein
    have bin:=inside (fun z=>bit (spare x a h s z)) w n l d (by omega)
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
  · have small:=Rule30GapBudget.at_most_two x law a h n w (by
      intro i hi
      cases e:x a (w+(i:Int)) with
      | false => rfl
      | true => exact False.elim (has ⟨i,hi,e⟩))
    have bd:=Nat.mul_le_mul_left s small
    omega

/-- The absolute number of unpaid first arrivals in any spatial interval
is uniformly bounded, independently of its width or of the horizon. -/
theorem six_exceptions (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (w : Int)
    (large : 90≤s) (old : threshold s≤h) :
    s*fCount x a h w n≤19*bCount x (a+h) w n+6*s := by
  let m:=Rule30DisjointCharges.m s
  have bnd:=scale s h large old
  have bound:12*m≤h := by
    have pp : 0<(2:Nat)^s:=Nat.pow_pos (by decide : 0<(2:Nat))
    have hs:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
    rw [Nat.mul_one] at hs
    change s≤s*(2*(2^s+1)) at hs
    dsimp [m,Rule30DisjointCharges.m,Rule30GapBudget.reach] at *;omega
  by_cases long : 2*m+1≤n
  · let k:=n-(2*m+1)
    have len:k+(2*m+1)=n := by dsimp [k];omega
    have f:=f_append x a h w k (2*m+1)
    rw [len] at f
    have tail:=small_count x law a h (2*m+1) (w+(k:Int)) (by omega)
    have drop:=Nat.mul_le_mul_left s tail
    have core:=clipped_nineteen x law a h s k w large old
    have use_:=near x law a h s k w large
    let P:=fun z=>bit (paid x a h s z)
    let S:=fun z=>bit (spare x a h s z)
    change s*earlyCount x a h s w k≤19*sumAt P (w+1) (k+2*m) at use_
    change s*fCount x a h w k≤4*s+s*earlyCount x a h s w k+19*sumAt S w k at core
    have insideB:=inside P w n 1 (k+2*m) (by omega)
    change sumAt P (w+1) (k+2*m)≤sumAt P w n at insideB
    have smallB:=Rule30NearSum.prefix_le (fun i:Nat=>S (w+(i:Int))) k n (by omega)
    change sumAt S w k≤sumAt S w n at smallB
    have whole:=split_population x a h s n w
    change sumAt P w n+sumAt S w n=bCount x (a+h) w n at whole
    rw [f,Nat.mul_add]
    omega
  · have small:=small_count x law a h n w (by omega)
    have cap:=Nat.mul_le_mul_left s small
    omega

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.clipped_nineteen
#print axioms Rule30DisjointCharges.six_exceptions
