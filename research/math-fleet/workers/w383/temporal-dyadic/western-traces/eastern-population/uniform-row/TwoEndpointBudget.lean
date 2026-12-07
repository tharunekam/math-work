prelude
import InteriorPrefixBudget
import LocalNineteen

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (Fresh threshold fCount bCount sumAt yes yes_iff)
open Rule30SharpFlipTransfer (bit)

private theorem initially_black (x:Nat→Int→Bool) (a h:Nat) (z:Int) (pos:0<h)
    (black:x a z=true) : fCount x a h z 1=0 := by
  have off:yes (Fresh x a h z)=false := by
    cases b:yes (Fresh x a h z) with
    | false=>rfl
    | true=>
      have no:=((yes_iff _).mp b).1 0 pos
      rw [Nat.add_zero] at no
      exact False.elim (Bool.noConfusion (black.symm.trans no))
  simp [fCount,sumAt,Rule30WindowSum.total,bit,off]

/-- A left guard, of any distance, suffices for the sharp allowance of two.
The final uncharged interval is either initially blank after one black cell
or has width at most the spacing threshold for three first arrivals. -/
theorem two_with_guard (x:Nat→Int→Bool) (law:RuleLaw x) (a h s n:Nat) (w c:Int)
    (large:90≤s) (age:threshold s≤h) (on:x a c=true) (cw:c≤w)
    (prior:∀z:Int,c<z→z≤w→x a z=false) :
    s*fCount x a h w n≤19*bCount x (a+h) w n+2*s := by
  let L:=2*m s+1
  have scale:=Rule30GapBudget.scale s h large age
  have thresholdL:L≤h/6+1 := by
    have pp:0<(2:Nat)^s:=Nat.pow_pos (by decide : 0<2)
    have ls:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
    rw [Nat.mul_one] at ls
    dsimp [L,m,Rule30GapBudget.reach] at *;omega
  by_cases room:L≤n
  · by_cases has:∃i,i<n ∧ x a (w+(i:Int))=true
    · obtain ⟨_,r,_,rn,_,br,_,post⟩:=Rule30GapBudget.endpoints (fun i:Nat=>x a (w+(i:Int))) n has
      let k:=min r (n-L)
      let t:=n-k
      have kr:k≤r := Nat.min_le_left _ _
      have kn:k≤n-L := Nat.min_le_right _ _
      have len:k+t=n := by dsimp [t];omega
      have tail:fCount x a h (w+(k:Int)) t≤2 := by
        by_cases cut:r≤n-L
        · have eq:k=r:=Nat.min_eq_left cut
          have tpos:0<t:=by dsimp [t];omega
          let remaining:=t-1
          have f:=Rule30GapBudget.f_append x a h (w+(k:Int)) 1 remaining
          rw [show 1+remaining=t by dsimp [remaining];omega] at f
          have zero:=initially_black x a h (w+(k:Int)) (by dsimp [Rule30GapBudget.radius] at scale;omega)
            (by simpa only [eq] using br)
          have atMost:=Rule30GapBudget.at_most_two x law a h remaining (w+(k:Int)+(1:Nat)) (by
            intro i hi
            have blank:=post (r+1+i) (by omega) (by dsimp [remaining,t] at *;omega)
            change x a (w+((r+1+i:Nat):Int))=false at blank
            rwa [show w+((r+1+i:Nat):Int)=w+(k:Int)+(1:Nat)+(i:Int) by omega] at blank)
          rw [f,zero,Nat.zero_add]
          exact atMost
        · have eq:k=n-L:=Nat.min_eq_right (by omega)
          exact Rule30GapBudget.small_count x law a h t (w+(k:Int)) (by dsimp [t];omega)
      let P:=fun z=>bit (paid x a h s z)
      let S:=fun z=>bit (spare x a h s z)
      have body:=interior_prefix x law a h s r k w c large age kr on cw prior br
      have near_:=near x law a h s k w large
      have inP:=Rule30GapBudget.inside P w n 1 (k+2*m s) (by dsimp [L] at *;omega)
      have inS:=Rule30NearSum.prefix_le (fun i:Nat=>S (w+(i:Int))) r n (by omega)
      change sumAt P (w+1) (k+2*m s)≤sumAt P w n at inP
      change sumAt S w r≤sumAt S w n at inS
      change s*earlyCount x a h s w k≤19*sumAt P (w+1) (k+2*m s) at near_
      change s*fCount x a h w k≤s*earlyCount x a h s w k+19*sumAt S w r at body
      have pop:=split_population x a h s n w
      change sumAt P w n+sumAt S w n=bCount x (a+h) w n at pop
      have loss:=Nat.mul_le_mul_left s tail
      have f:=Rule30GapBudget.f_append x a h w k t
      rw [len] at f
      rw [f,Nat.mul_add]
      omega
    · have blank:=Rule30GapBudget.at_most_two x law a h n w (by
        intro i hi
        cases b:x a (w+(i:Int)) with
        | false=>rfl
        | true=>exact False.elim (has ⟨i,hi,b⟩))
      have loss:=Nat.mul_le_mul_left s blank
      omega
  · have short:=Rule30GapBudget.small_count x law a h n w (by omega)
    have loss:=Nat.mul_le_mul_left s short
    omega

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.two_with_guard
