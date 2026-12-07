prelude
import BlankInterval

namespace Rule30GapBudget
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)
open Rule30PairSeparation (RuleLaw)

theorem endpoints (P : Nat→Bool) (n : Nat) (present : ∃i,i<n ∧ P i=true) :
    ∃l r:Nat,l≤r ∧ r<n ∧ P l=true ∧ P r=true ∧
      (∀i,i<l→P i=false) ∧ (∀i,r<i→i<n→P i=false) := by
  obtain ⟨i,iN,on⟩:=present
  obtain ⟨l,ln,lc,pre⟩:=first_or_end P n
  let R:=fun j=>P (n-1-j)
  obtain ⟨v,vn,vc,rev⟩:=first_or_end R n
  have il : l≤i := by
    by_cases h:i<l
    · exact False.elim (Bool.noConfusion (on.symm.trans (pre i h)))
    · omega
  have iv : v≤n-1-i := by
    by_cases h:n-1-i<v
    · have no:=rev (n-1-i) h
      change P (n-1-(n-1-i))=false at no
      rw [show n-1-(n-1-i)=i by omega] at no
      exact False.elim (Bool.noConfusion (on.symm.trans no))
    · omega
  let r:=n-1-v
  refine ⟨l,r,by dsimp [r];omega,by dsimp [r];omega,lc.resolve_left (by omega),
    vc.resolve_left (by omega),pre,?_⟩
  intro j rj jn
  have no:=rev (n-1-j) (by dsimp [r] at rj;omega)
  change P (n-1-(n-1-j))=false at no
  rwa [show n-1-(n-1-j)=j by omega] at no

private theorem two_points (P : Nat→Bool) (n l r : Nat)
    (only : ∀i,i<n→P i=true→i=l ∨ i=r) : total (fun i=>bit (P i)) n≤2 := by
  let p (k i:Nat) := if i=k then 1 else 0
  have one (k m:Nat) : total (p k) m=(if k<m then 1 else 0) := by
    induction m with
    | zero => simp [total]
    | succ m ih => rw [total,ih];dsimp [p];split <;> split <;> split <;> omega
  have b:=Rule30NearSum.monotone (fun i=>bit (P i)) (fun i=>p l i+p r i) n (by
    intro i hi
    cases e:P i with
    | false => exact Nat.zero_le _
    | true =>
      have either:=only i hi e
      dsimp [bit,p]
      split <;> split <;> omega)
  rw [Rule30NearSum.distribute,one,one] at b
  split at b <;> split at b <;> omega

theorem small_count (x : Nat→Int→Bool) (law : RuleLaw x) (a h n : Nat) (w : Int)
    (small : n≤h/6+1) : fCount x a h w n≤2 := by
  let P:=fun i:Nat=>yes (Fresh x a h (w+(i:Int)))
  by_cases has : ∃i,i<n ∧ P i=true
  · obtain ⟨l,r,lr,rn,lv,rv,pre,post⟩:=endpoints P n has
    apply two_points P n l r
    intro i iN on
    have lo : l≤i := by
      by_cases b:i<l
      · exact False.elim (Bool.noConfusion (on.symm.trans (pre i b)))
      · omega
    have hi : i≤r := by
      by_cases b:r<i
      · exact False.elim (Bool.noConfusion (on.symm.trans (post i b iN)))
      · omega
    by_cases e : i=l ∨ i=r
    · exact e
    · have lf:Fresh x a h (w+(l:Int)) := (yes_iff _).mp lv
      have rg:Fresh x a h (w+(r:Int)) := (yes_iff _).mp rv
      change Rule30WhiteWall.arrival x a h (w+(r:Int)) at rg
      have mid:Fresh x a h (w+(i:Int)) := (yes_iff _).mp on
      have rd : w+(l:Int)+((r-l:Nat):Int)=w+(r:Int) := by omega
      have id : w+(l:Int)+((i-l:Nat):Int)=w+(i:Int) := by omega
      have spacing:=Rule30WhiteWall.three_arrivals x law a h (r-l) (i-l) (w+(l:Int)) lf.1
        (by simpa only [rd] using rg) (by omega) (by simpa only [id] using mid.2)
      omega
  · apply two_points P n 0 0
    intro i hi on
    exact False.elim (has ⟨i,hi,on⟩)

end Rule30GapBudget
#print axioms Rule30GapBudget.endpoints
#print axioms Rule30GapBudget.small_count
