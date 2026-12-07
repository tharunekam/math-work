prelude
import GapPopulation

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30SharpFlipTransfer (bit)

theorem f_append (x : Nat→Int→Bool) (a h : Nat) (c : Int) (k n : Nat) :
    fCount x a h c (k+n)=fCount x a h c k+fCount x a h (c+(k:Int)) n :=
  sumAt_append _ _ _ _

theorem e_append (x : Nat→Int→Bool) (a h s : Nat) (c : Int) (k n : Nat) :
    eCount x a h s c (k+n)=eCount x a h s c k+eCount x a h s (c+(k:Int)) n :=
  sumAt_append _ _ _ _

theorem b_append (x : Nat→Int→Bool) (t : Nat) (c : Int) (k n : Nat) :
    bCount x t c (k+n)=bCount x t c k+bCount x t (c+(k:Int)) n :=
  sumAt_append _ _ _ _

/-- Sum the gap estimates between any two initially black endpoints. The
proof splits at an actual initial black site, and the population intervals
reserved for successive long gaps are disjoint. -/
theorem interior (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (c : Int)
    (large : 90≤s) (old : threshold s≤h)
    (left : x a c=true) (right : x a (c+(n:Int))=true) :
    s*fCount x a h c n ≤ s*eCount x a h s c n+
      12*bCount x (a+h) (c-(h:Int)+(reach s:Int)) n := by
  induction n using Nat.strongRecOn generalizing c with
  | _ n ih =>
    by_cases cut : ∃k:Nat,0<k ∧ k<n ∧ x a (c+(k:Int))=true
    · obtain ⟨k,kp,kn,mid⟩:=cut
      let d:=n-k
      have kd : k+d=n := by dsimp [d];omega
      have endpt : c+(k:Int)+(d:Int)=c+(n:Int) := by omega
      have first:=ih k kn c left mid
      have second:=ih d (by dsimp [d];omega) (c+(k:Int)) mid (by rwa [endpt])
      have f:=f_append x a h c k d
      have e:=e_append x a h s c k d
      have b:=b_append x (a+h) (c-(h:Int)+(reach s:Int)) k d
      rw [kd] at f e b
      rw [show c-(h:Int)+(reach s:Int)+(k:Int)=c+(k:Int)-(h:Int)+(reach s:Int) by omega] at b
      rw [f,e,b,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      omega
    · have gap (w : Int) (cw : c<w) (wn : w<c+(n:Int)) : x a w=false := by
        let k:=(w-c).toNat
        have kp : 0<k := by dsimp [k];omega
        have kn : k<n := by dsimp [k];omega
        have loc : c+(k:Int)=w := by dsimp [k];omega
        cases v : x a w with
        | false => rfl
        | true => exact False.elim (cut ⟨k,kp,kn,by rwa [loc]⟩)
      by_cases short : n<2*(h-radius s+1)
      · have sc:=Nat.mul_le_mul_left s (short_gap x law a h s n c large old short left right gap)
        omega
      · have bounds:=scale s h large old
        let P:=fun i:Nat=>yes (Fresh x a h (c+(i:Int)))
        have fc:=far_gap x law a h s n c old bounds.1 bounds.2.1 (by omega) left right gap P
          (fun _ _ mark=>(yes_iff _).mp mark)
        change s*fCount x a h c n≤12*bCount x (a+h) (c+(n:Int)-(h:Int)) (reach s) at fc
        have fit : reach s≤n := by omega
        have contained:=inside (fun z=>bit (x (a+h) z)) (c-(h:Int)+(reach s:Int)) n
          (n-reach s) (reach s) (by omega)
        change bCount x (a+h) (c-(h:Int)+(reach s:Int)+((n-reach s:Nat):Int)) (reach s)≤
            bCount x (a+h) (c-(h:Int)+(reach s:Int)) n at contained
        rw [show c-(h:Int)+(reach s:Int)+((n-reach s:Nat):Int)=c+(n:Int)-(h:Int) by omega] at contained
        omega

end Rule30GapBudget
#print axioms Rule30GapBudget.interior
