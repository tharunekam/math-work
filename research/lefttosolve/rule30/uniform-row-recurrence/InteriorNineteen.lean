prelude
import SpareFar

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (Fresh reach threshold sumAt fCount yes yes_iff)
open Rule30ArrivalSeparation (WithSlack)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

private theorem short_gap (x : Nat→Int→Bool) (law : RuleLaw x) (a h s g : Nat) (c : Int)
    (large:90≤s) (old:threshold s≤h) (short:g<2*(h-r s+1))
    (left:x a c=true) (right:x a (c+(g:Int))=true)
    (clear:∀z:Int,c<z→z<c+(g:Int)→x a z=false) :
    fCount x a h c g≤earlyCount x a h s c g := by
  have scale:=Rule30GapBudget.scale s h large old
  have hs:s≤h := by
    have pp : 0<2^s:=Nat.pow_pos (by decide : 0<2)
    have hs:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
    rw [Nat.mul_one] at hs
    change s≤s*(2*(2^s+1)) at hs
    dsimp [reach] at scale
    omega
  change total _ g≤total _ g
  apply Rule30NearSum.monotone
  intro i ig
  change bit (yes (Fresh x a h (c+(i:Int))))≤bit (yes (WithSlack x a h (r s) (c+(i:Int))))
  cases e:yes (Fresh x a h (c+(i:Int))) with
  | false => exact Nat.zero_le _
  | true =>
    have fresh:=(yes_iff _).mp e
    have mid:=Rule30GapBudget.shape x law a h c (c+(g:Int)) (c+(i:Int))
      (by omega) (by omega) (Or.inl left) (Or.inl right) clear fresh
    rw [if_pos (by dsimp [r] at *;omega)] at mid
    have witness:WithSlack x a h (r s) (c+(i:Int)) := by
      refine ⟨fresh,g-i,by omega,by dsimp [r] at *;omega,?_,?_⟩
      · rwa [show c+(i:Int)+((g-i:Nat):Int)=c+(g:Int) by omega]
      · intro j hj
        exact clear _ (by omega) (by omega)
    rw [(yes_iff _).mpr witness]
    exact Nat.le_refl _

/-- The spatial budget of unreserved black sites pays all first arrivals
in the interior except for those already assigned near charges. -/
theorem interior (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (c : Int)
    (large:90≤s) (old:threshold s≤h) (left:x a c=true) (right:x a (c+(n:Int))=true) :
    s*fCount x a h c n≤s*earlyCount x a h s c n+
      19*sumAt (fun v=>bit (spare x a h s v)) c n := by
  induction n using Nat.strongRecOn generalizing c with
  | _ n ih =>
    by_cases inside:∃i:Nat,0<i ∧ i<n ∧ x a (c+(i:Int))=true
    · obtain ⟨i,ip,il,hit⟩:=inside
      let k:=n-i
      have split_:i+k=n := by dsimp [k];omega
      have p:=ih i il c left hit
      have q:=ih k (by dsimp [k];omega) (c+(i:Int)) hit (by
        rwa [show c+(i:Int)+(k:Int)=c+(n:Int) by omega])
      rw [←split_,Rule30GapBudget.f_append,Nat.mul_add]
      change _≤s*sumAt _ c (i+k)+19*sumAt _ c (i+k)
      rw [Rule30GapBudget.sumAt_append,Rule30GapBudget.sumAt_append,Nat.mul_add,Nat.mul_add]
      change s*fCount x a h c i + s*fCount x a h (c+(i:Int)) k≤
        s*earlyCount x a h s c i + s*earlyCount x a h s (c+(i:Int)) k +
        (19*sumAt (fun v=>bit (spare x a h s v)) c i+
        19*sumAt (fun v=>bit (spare x a h s v)) (c+(i:Int)) k)
      omega
    · have clear (z:Int) (lo:c<z) (hi:z<c+(n:Int)):x a z=false := by
        let i:=(z-c).toNat
        have loc:c+(i:Int)=z := by dsimp [i];omega
        cases e:x a z with
        | false => rfl
        | true => exact False.elim (inside ⟨i,by dsimp [i];omega,by dsimp [i];omega,by rwa [loc]⟩)
      by_cases small:n<2*(h-r s+1)
      · have weight:=Nat.mul_le_mul_left s (short_gap x law a h s n c large old small left right clear)
        omega
      · have far:=long_gap x law a h s n c large old (by omega) left right clear
        omega

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.interior
