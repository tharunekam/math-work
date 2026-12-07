prelude
import TwoEndpointBudget

namespace Rule30DisjointCharges
open Rule30GapBudget (threshold fCount bCount Fresh yes)
open Rule30PairSeparation (RuleLaw light_cone)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

private def generated (f : Int→Bool) : Nat→Int→Bool
  | 0=>f
  | t+1=>fun z=>generated f t (z-1) ^^ (generated f t z || generated f t (z+1))

private theorem congr_sum (f g : Nat→Nat) (n:Nat) (same : ∀i,i<n→f i=g i) :
    total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i hi=>same i (by omega)),same n (by omega)]

/-- A spatial interval in an arbitrary full-line orbit, with no assumption
on either end of the initial row. Two unpaid first arrivals suffice uniformly
over all laboratory intervals and arbitrary initial data. -/
theorem two_exceptions (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (w : Int)
    (large : 90≤s) (old : threshold s≤h) :
    s*fCount x a h w n ≤ 19*bCount x (a+h) w n+2*s := by
  let c:=w-(h:Int)-1
  let d:=w+(n:Int)+(h:Int)
  let q:=fun z:Int=>if z=c ∨ z=d then true else if c<z ∧ z<d then x a z else false
  let y:=generated q
  have ly : RuleLaw y := fun _ _=>rfl
  have low : y 0 c=true := by change q c=true;simp [q]
  have same (i k : Nat) (inside:i<n) (past:k≤h) :
      x (a+k) (w+(i:Int))=y k (w+(i:Int)) := by
    apply light_cone x y law ly a (c+1) (d-1) _ k _ (by dsimp [c];omega) (by dsimp [d];omega)
    intro z lo hi
    change x a z=q z
    simp [q,show z≠c by omega,show z≠d by omega,show c<z by omega,show z<d by omega]
  have F : fCount x a h w n=fCount y 0 h w n := by
    apply congr_sum
    intro i iN
    have eq : Fresh x a h (w+(i:Int)) ↔ Fresh y 0 h (w+(i:Int)) := by
      change ((∀k<h,x (a+k) (w+(i:Int))=false) ∧ x (a+h) (w+(i:Int))=true) ↔
        (∀k<h,y (0+k) (w+(i:Int))=false) ∧ y (0+h) (w+(i:Int))=true
      simp only [Nat.zero_add,same i h iN (Nat.le_refl _)]
      constructor
      · intro ⟨prev,now⟩
        exact ⟨fun k kh=>(same i k iN (by omega)).symm.trans (prev k kh),now⟩
      · intro ⟨prev,now⟩
        exact ⟨fun k kh=>(same i k iN (by omega)).trans (prev k kh),now⟩
    change bit (yes (Fresh x a h (w+(i:Int))))=bit (yes (Fresh y 0 h (w+(i:Int))))
    rw [propext eq]
  have B : bCount x (a+h) w n=bCount y h w n := by
    apply congr_sum
    intro i iN
    exact congrArg bit (same i h iN (Nat.le_refl _))

  obtain ⟨j,_,first,blank⟩:=Rule30GapBudget.first_or_end (fun i:Nat=>y 0 (w-(i:Int))) (h+2)
  have on:y 0 (w-(j:Int))=true := by
    rcases first with end_|hit
    · have off:=blank (h+1) (by omega)
      change y 0 (w-((h+1:Nat):Int))=false at off
      rw [show w-((h+1:Nat):Int)=c by dsimp [c];omega] at off
      exact False.elim (Bool.noConfusion (low.symm.trans off))
    · exact hit
  have prior (z:Int) (lo:w-(j:Int)<z) (hi:z≤w) : y 0 z=false := by
    let i:=(w-z).toNat
    have off:=blank i (by dsimp [i];omega)
    change y 0 (w-(i:Int))=false at off
    rwa [show w-(i:Int)=z by dsimp [i];omega] at off
  have result:=two_with_guard y ly 0 h s n w (w-(j:Int)) large old on (by omega) prior
  rw [F,B]
  simpa only [Nat.zero_add] using result

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.two_exceptions
