prelude
import InteriorNineteen
import ExteriorReturns
import UniformRowReturns

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (Fresh reach threshold sumAt bCount fCount)
open Rule30SharpFlipTransfer (bit)

theorem split_population (x:Nat→Int→Bool) (a h s n:Nat) (c:Int) :
    sumAt (fun z=>bit (paid x a h s z)) c n+
    sumAt (fun z=>bit (spare x a h s z)) c n=bCount x (a+h) c n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (sumAt (fun z=>bit (paid x a h s z)) c n+bit (paid x a h s (c+(n:Int)))) +
      (sumAt (fun z=>bit (spare x a h s z)) c n+bit (spare x a h s (c+(n:Int)))) =
      bCount x (a+h) c n+bit (x (a+h) (c+(n:Int)))
    have v:=partition x a h s (c+(n:Int))
    omega

private theorem spare_west (x:Nat→Int→Bool) (law:RuleLaw x) (a h s:Nat) (c v:Int)
    (large:90≤s) (old:threshold s≤h) (west:∀z:Int,z<c→x a z=false)
    (left:v≤c) : spare x a h s v=x (a+h) v := by
  have no:¬Reserved x a h s v := by
    rintro ⟨z,early,below,_⟩
    have bound:=Rule30GapBudget.scale s h large old
    have hs:s≤h := by
      have pp:0<(2:Nat)^s:=Nat.pow_pos (by decide : 0<(2:Nat))
      have hs:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
      rw [Nat.mul_one] at hs
      change s≤s*(2*(2^s+1)) at hs
      dsimp [reach] at bound
      omega
    let j:=2*((h-2)/2)+1
    have pair:=Rule30ArrivalSeparation.marker x law a h (r s) z (by dsimp [r];omega) early
    have on:=pair.1 j (by dsimp [r,j];omega) (by dsimp [j];omega)
    rw [west _ (by omega),show j%2=1 by dsimp [j];omega] at on
    contradiction
  have no_:Rule30GapBudget.yes (Reserved x a h s v)=false := by
    cases q:Rule30GapBudget.yes (Reserved x a h s v) with
    | false=>rfl
    | true=>exact False.elim (no ((Rule30GapBudget.yes_iff _).mp q))
  simp [spare,no_]

theorem finite_nineteen (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (c : Int)
    (large:90≤s) (old:threshold s≤h) (left:x a c=true) (right:x a (c+(n:Int))=true)
    (west:∀z:Int,z<c→x a z=false) (east:∀z:Int,c+(n:Int)<z→x a z=false) :
    s*fCount x a h (c-(h:Int)) (h+n+h+1)≤
      19*bCount x (a+h) (c-(h:Int)) (h+n+h+1) := by
  let t:=a+h
  let w:=c-(h:Int)
  let N:=h+n+h+1
  let P:=fun z=>bit (paid x a h s z)
  let S:=fun z=>bit (spare x a h s z)
  have bounds:=Rule30GapBudget.scale s h large old
  have inner:=interior x law a h s n c large old left right
  have near_:=near x law a h s n c large
  have paid_us:=Rule30GapBudget.inside P w N (h+1) (n+2*m s) (by
    dsimp [N,m];dsimp [Rule30GapBudget.radius] at bounds;omega)
  rw [show w+((h+1:Nat):Int)=c+1 by dsimp [w];omega] at paid_us
  have near_full:s*earlyCount x a h s c n≤19*sumAt P w N :=
    Nat.le_trans near_ (Nat.mul_le_mul_left 19 paid_us)
  have census:=Rule30Leading.excised_census x law a h s 0 c left (fun z _ lt=>west z lt) old
  rw [Nat.zero_add,Rule30GapBudget.tally_total] at census
  change s≤bCount x t w (reach s) at census
  have replace (u:Nat) (hu:u≤reach s): bCount x t w u=sumAt S w u := by
    induction u with
    | zero=>rfl
    | succ j ih=>
      change bCount x t w j+bit (x t (w+(j:Int)))=sumAt S w j+bit (spare x a h s (w+(j:Int)))
      rw [ih (by omega),spare_west x law a h s c (w+(j:Int)) large old west (by dsimp [w];omega)]
  rw [replace _ (Nat.le_refl _)] at census
  have insideL:=Rule30NearSum.prefix_le (fun i:Nat=>S (w+(i:Int))) (reach s) h (by omega)
  change sumAt S w (reach s)≤sumAt S w h at insideL
  have insideI:=Rule30NearSum.prefix_le (fun i:Nat=>S (w+(i:Int))) (h+n) N (by dsimp [N];omega)
  change sumAt S w (h+n)≤sumAt S w N at insideI
  rw [Rule30GapBudget.sumAt_append,show w+(h:Int)=c by dsimp [w];omega] at insideI
  have lef:=Nat.mul_le_mul_left s (Rule30GapBudget.exterior_left x law a h c left west)
  have rig:=Nat.mul_le_mul_left s (Rule30GapBudget.exterior_right x law a h (c+(n:Int)) right east)
  rw [Nat.mul_one] at lef rig
  change s*fCount x a h w h≤s at lef
  have f1:=Rule30GapBudget.f_append x a h w h n
  have f2:=Rule30GapBudget.f_append x a h w (h+n) (h+1)
  rw [show w+(h:Int)=c by dsimp [w];omega] at f1
  rw [show w+((h+n:Nat):Int)=c+(n:Int) by dsimp [w];omega,f1] at f2
  change fCount x a h w N=fCount x a h w h+fCount x a h c n+fCount x a h (c+(n:Int)) (h+1) at f2
  have split_:=split_population x a h s N w
  change sumAt P w N+sumAt S w N=bCount x t w N at split_
  change s*fCount x a h c n≤s*earlyCount x a h s c n+19*sumAt S c n at inner
  change s*fCount x a h w N≤19*bCount x t w N
  rw [f2,Nat.mul_add,Nat.mul_add]
  omega

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.finite_nineteen
