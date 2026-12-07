prelude
import GapPrefixBudget

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (Fresh reach threshold fCount sumAt yes yes_iff)
open Rule30SharpFlipTransfer (bit)

/-- The fresh and early counts stop at k, while the spare-site count can
extend through successive original gaps to the black endpoint at n. -/
theorem interior_prefix (x:Nat→Int→Bool) (law:RuleLaw x) (a h s n k:Nat) (w c:Int)
    (large:90≤s) (age:threshold s≤h) (limit:k≤n) (oldLeft:x a c=true) (cw:c≤w)
    (previous:∀z:Int,c<z→z≤w→x a z=false) (end_:x a (w+(n:Int))=true) :
    s*fCount x a h w k≤s*earlyCount x a h s w k+
      19*sumAt (fun z=>bit (spare x a h s z)) w n := by
  induction n using Nat.strongRecOn generalizing k w c with
  | _ n ih =>
    let S:=fun z=>bit (spare x a h s z)
    by_cases mid:∃i:Nat,0<i ∧ i<n ∧ x a (w+(i:Int))=true
    · obtain ⟨i,ip,il,hit⟩:=mid
      let m:=n-i
      have len:i+m=n := by dsimp [m];omega
      by_cases before:k≤i
      · have L:=ih i il k w c before oldLeft cw previous hit
        have pre:=Rule30NearSum.prefix_le (fun j:Nat=>S (w+(j:Int))) i n (by omega)
        change sumAt S w i≤sumAt S w n at pre
        change s*fCount x a h w k≤s*earlyCount x a h s w k+19*sumAt S w i at L
        change _≤_+19*sumAt S w n
        omega
      · let u:=k-i
        have cu:i+u=k := by dsimp [u];omega
        have L:=ih i il i w c (Nat.le_refl _) oldLeft cw previous hit
        have R:=ih m (by dsimp [m];omega) u (w+(i:Int)) (w+(i:Int)) (by dsimp [u,m];omega)
          hit (Int.le_refl _) (fun _ p q=>False.elim (by omega)) (by
            rwa [show w+(i:Int)+(m:Int)=w+(n:Int) by omega])
        rw [←cu,Rule30GapBudget.f_append,Nat.mul_add]
        change _≤s*sumAt _ w (i+u)+19*sumAt S w n
        rw [←len,Rule30GapBudget.sumAt_append,Rule30GapBudget.sumAt_append,Nat.mul_add,Nat.mul_add]
        change _≤(s*earlyCount x a h s w i+s*earlyCount x a h s (w+(i:Int)) u)+
          (19*sumAt S w i+19*sumAt S (w+(i:Int)) m)
        change s*fCount x a h w i≤s*earlyCount x a h s w i+19*sumAt S w i at L
        change s*fCount x a h (w+(i:Int)) u≤s*earlyCount x a h s (w+(i:Int)) u+
          19*sumAt S (w+(i:Int)) m at R
        omega
    · let g:=(w+(n:Int)-c).toNat
      have eq:c+(g:Int)=w+(n:Int) := by dsimp [g];omega
      apply observed_prefix x law a h s g n k c w large age oldLeft (by rwa [eq]) _ limit cw eq.symm
      intro z lo hi
      by_cases atLeft:z≤w
      · exact previous z lo atLeft
      · let j:=(z-w).toNat
        have loc:w+(j:Int)=z := by dsimp [j];omega
        cases v:x a z with
        | false => rfl
        | true => exact False.elim (mid ⟨j,by dsimp [j];omega,by dsimp [j];omega,by rwa [loc]⟩)

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.interior_prefix
