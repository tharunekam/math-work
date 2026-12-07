prelude
import GapPopulation

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

private theorem single_bound (p : Nat→Bool) (n k : Nat)
    (only : ∀i,i<n→p i=true→i=k) : total (fun i=>bit (p i)) n≤1 := by
  have one (m : Nat) : total (fun i=>if i=k then 1 else 0) m=(if k<m then 1 else 0) := by
    induction m with
    | zero => simp [total]
    | succ m ih => rw [total,ih];split <;> split <;> split <;> omega
  have bd:=Rule30NearSum.monotone (fun i=>bit (p i)) (fun i=>if i=k then 1 else 0) n
    (by
      intro i hi
      cases v : p i with
      | false => simp [bit]
      | true => simp [bit,only i hi v])
  rw [one] at bd
  split at bd <;> omega

theorem exterior_left (x : Nat→Int→Bool) (law : RuleLaw x) (a h : Nat) (c : Int)
    (first : x a c=true) (empty : ∀w:Int,w<c→x a w=false) :
    fCount x a h (c-(h:Int)) h≤1 := by
  apply single_bound _ _ 0
  intro i ih mark
  have fresh : Fresh x a h (c-(h:Int)+(i:Int)) := (yes_iff _).mp mark
  let d:=h-i
  let z:=c-(h:Int)+(i:Int)
  have apex : z+(d:Int)=c := by dsimp [z,d];omega
  have step:=Rule30FirstArrival.right_corner x law a d z (by rwa [apex])
    (fun w _ lt=>empty w (by omega))
  by_cases zero : i=0
  · exact zero
  · have before:=fresh.1 d (by dsimp [d];omega)
    exact False.elim (Bool.noConfusion (step.symm.trans before))

theorem exterior_right (x : Nat→Int→Bool) (law : RuleLaw x) (a h : Nat) (d : Int)
    (last : x a d=true) (empty : ∀w:Int,d<w→x a w=false) :
    fCount x a h d (h+1)≤1 := by
  apply single_bound _ _ h
  intro i ih mark
  have fresh : Fresh x a h (d+(i:Int)) := (yes_iff _).mp mark
  have step:=Rule30FirstArrival.left_corner x law a i (d+(i:Int))
    (by rwa [show d+(i:Int)-(i:Int)=d by omega])
    (fun w lt _=>empty w (by omega))
  by_cases eq : i=h
  · exact eq
  · exact False.elim (Bool.noConfusion (step.symm.trans (fresh.1 i (by omega))))

theorem terminal_support (x : Nat→Int→Bool) (law : RuleLaw x) (a h n : Nat) (c z : Int)
    (west : ∀w:Int,w<c→x a w=false) (east : ∀w:Int,c+(n:Int)<w→x a w=false)
    (out : z<c-(h:Int) ∨ c+(n:Int)+(h:Int)<z) : x (a+h) z=false := by
  apply Rule30FirstArrival.empty_cone x law a h z
  intro w lo hi
  rcases out with l|r
  · exact west w (by omega)
  · exact east w (by omega)

end Rule30GapBudget
#print axioms Rule30GapBudget.exterior_left
#print axioms Rule30GapBudget.exterior_right
#print axioms Rule30GapBudget.terminal_support
