prelude
import UniformRowReturns

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

/-- Search a finite interval, returning the one-past-end index if empty. -/
theorem first_or_end (p : Nat→Bool) (n : Nat) :
    ∃j:Nat,j≤n ∧ (j=n ∨ p j=true) ∧ ∀i,i<j→p i=false := by
  induction n with
  | zero => exact ⟨0,by omega,Or.inl rfl,by intro i hi;omega⟩
  | succ n ih =>
    obtain ⟨j,jn,case_,blank⟩:=ih
    by_cases h : p j=true
    · exact ⟨j,by omega,Or.inr h,blank⟩
    · have eq:j=n := case_.resolve_right h
      subst j
      refine ⟨n+1,by omega,Or.inl rfl,?_⟩
      intro i hi
      by_cases same:i=n
      · subst i
        cases q:p n with
        | false => rfl
        | true => exact False.elim (h q)
      · exact blank i (by omega)

private theorem three_points (P : Nat→Bool) (n a b c : Nat)
    (cover : ∀i,i<n→P i=true→i=a ∨ i=b ∨ i=c) :
    total (fun i=>bit (P i)) n≤3 := by
  let pt (k i:Nat) := if i=k then 1 else 0
  have single (k m : Nat) : total (pt k) m=(if k<m then 1 else 0) := by
    induction m with
    | zero => simp [total]
    | succ m ih => rw [total,ih];dsimp [pt];split <;> split <;> split <;> omega
  have h:=Rule30NearSum.monotone (fun i=>bit (P i)) (fun i=>pt a i+pt b i+pt c i) n (by
    intro i hi
    cases e:P i with
    | false => exact Nat.zero_le _
    | true =>
      have v:=cover i hi e
      dsimp [bit,pt]
      split <;> split <;> split <;> omega)
  rw [Rule30NearSum.distribute,Rule30NearSum.distribute,single,single,single] at h
  split at h <;> split at h <;> split at h <;> omega

private theorem candidate (x : Nat→Int→Bool) (law : RuleLaw x) (a h : Nat) (l r z : Int)
    (lo:l≤z) (hi:z≤r) (left:x a l=true ∨ l<z-(h:Int)) (right:x a r=true ∨ z+(h:Int)<r)
    (blank : ∀w:Int,l<w→w<r→x a w=false) (mark:Fresh x a h z) :
    2*z=l+r ∨ z=l+(h:Int) ∨ z=r-(h:Int) := by
  by_cases tie : 2*z=l+r
  · exact Or.inl tie
  have old : ¬(l<z-(h:Int) ∧ z+(h:Int)<r) := by
    intro ⟨L,R⟩
    have bad:=Rule30FirstArrival.empty_cone x law a h z (fun u lo hi=>blank u (by omega) (by omega))
    exact Bool.noConfusion (mark.2.symm.trans bad)
  by_cases low : 2*z<l+r
  · have near : z-l≤(h:Int) := by omega
    let k:=(z-l).toNat
    have loc : z-(k:Int)=l := by dsimp [k];omega
    have hl:=left.resolve_right (by omega)
    have atK:=Rule30FirstArrival.left_corner x law a k z (by rwa [loc])
      (fun w a b=>blank w (by omega) (by dsimp [k] at *;omega))
    by_cases le:k<h
    · exact False.elim (Bool.noConfusion (atK.symm.trans (mark.1 k le)))
    · exact Or.inr (Or.inl (by dsimp [k] at *;omega))
  · have near : r-z≤(h:Int) := by omega
    let k:=(r-z).toNat
    have loc : z+(k:Int)=r := by dsimp [k];omega
    have hr:=right.resolve_right (by omega)
    have atK:=Rule30FirstArrival.right_corner x law a k z (by rwa [loc])
      (fun w a b=>blank w (by dsimp [k] at *;omega) (by omega))
    by_cases le:k<h
    · exact False.elim (Bool.noConfusion (atK.symm.trans (mark.1 k le)))
    · exact Or.inr (Or.inr (by dsimp [k] at *;omega))

/-- Even if the initial row has no black site on one or both sides, a
spatial interval that is initially all white has at most three simultaneous
first arrivals at any fixed horizon. -/
theorem blank_interval (x : Nat→Int→Bool) (law : RuleLaw x) (a h n : Nat) (w : Int)
    (empty : ∀i:Nat,i<n→x a (w+(i:Int))=false) : fCount x a h w n≤3 := by
  obtain ⟨u,ul,left,wl⟩:=first_or_end (fun i:Nat=>x a (w-(i:Int))) (h+1)
  obtain ⟨v,vr,right,wr⟩:=first_or_end (fun i:Nat=>x a (w+(n:Int)+(i:Int))) (h+1)
  let l:=w-(u:Int)
  let r:=w+(n:Int)+(v:Int)
  have clear (z:Int) (lz:l<z) (zr:z<r) : x a z=false := by
    by_cases low : z<w
    · let i:=(w-z).toNat
      have eq : w-(i:Int)=z := by dsimp [i];omega
      have off:=wl i (by dsimp [i,l] at *;omega)
      simpa only [eq] using off
    by_cases mid : z<w+(n:Int)
    · let i:=(z-w).toNat
      have eq : w+(i:Int)=z := by dsimp [i];omega
      have off:=empty i (by dsimp [i];omega)
      rwa [eq] at off
    · let i:=(z-(w+(n:Int))).toNat
      have eq : w+(n:Int)+(i:Int)=z := by dsimp [i];omega
      have off:=wr i (by dsimp [i,r] at *;omega)
      simpa only [eq] using off
  apply three_points _ _ (((l+r)/2-w).toNat) ((l+(h:Int)-w).toNat) ((r-(h:Int)-w).toNat)
  intro i iN hit
  have pos:Fresh x a h (w+(i:Int)) := (yes_iff _).mp hit
  have cand:=candidate x law a h l r (w+(i:Int)) (by dsimp [l];omega) (by dsimp [r];omega)
    (by rcases left with e|b; exact Or.inr (by dsimp [l];omega); exact Or.inl b)
    (by rcases right with e|b; exact Or.inr (by dsimp [r];omega); exact Or.inl b) clear pos
  omega

end Rule30GapBudget
#print axioms Rule30GapBudget.blank_interval
