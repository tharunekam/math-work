prelude
import BlankInterval

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

theorem point_bound (P : Nat→Bool) (n a b : Nat)
    (cover : ∀i,i<n→P i=true→i=a ∨ i=b) :
    total (fun i=>bit (P i)) n≤(if a=b then 1 else 2) := by
  let pt (k i:Nat) := if i=k then 1 else 0
  have single (k m : Nat) : total (pt k) m=(if k<m then 1 else 0) := by
    induction m with
    | zero => simp [total]
    | succ m ih => rw [total,ih];dsimp [pt];split <;> split <;> split <;> omega
  have h:=Rule30NearSum.monotone (fun i=>bit (P i)) (fun i=>pt a i+(if a=b then 0 else pt b i)) n (by
    intro i hi
    cases e:P i with
    | false => exact Nat.zero_le _
    | true =>
      have v:=cover i hi e
      dsimp [bit,pt]
      by_cases eq : a=b <;> simp [eq] at * <;> split <;> simp_all
  )
  by_cases eq:a=b
  · simp only [if_pos eq,Nat.add_zero] at h ⊢
    rw [single] at h
    split at h <;> omega
  · simp only [if_neg eq] at h ⊢
    rw [Rule30NearSum.distribute,single,single] at h
    split at h <;> split at h <;> omega

theorem shape (x : Nat→Int→Bool) (law : RuleLaw x) (a h : Nat) (l r z : Int)
    (lo:l≤z) (hi:z≤r) (left:x a l=true ∨ l<z-(h:Int)) (right:x a r=true ∨ z+(h:Int)<r)
    (blank : ∀w:Int,l<w→w<r→x a w=false) (mark:Fresh x a h z) :
    (if r-l≤2*(h:Int) then 2*z=l+r else z=l+(h:Int) ∨ z=r-(h:Int)) := by
  have old : ¬(l<z-(h:Int) ∧ z+(h:Int)<r) := by
    intro ⟨L,R⟩
    have bad:=Rule30FirstArrival.empty_cone x law a h z (fun u lo hi=>blank u (by omega) (by omega))
    exact Bool.noConfusion (mark.2.symm.trans bad)
  by_cases tie : 2*z=l+r
  · rw [if_pos (by omega)];exact tie
  by_cases low : 2*z<l+r
  · have near : z-l≤(h:Int) := by omega
    let k:=(z-l).toNat
    have loc : z-(k:Int)=l := by dsimp [k];omega
    have hl:=left.resolve_right (by omega)
    have atK:=Rule30FirstArrival.left_corner x law a k z (by rwa [loc])
      (fun w a b=>blank w (by omega) (by dsimp [k] at *;omega))
    by_cases le:k<h
    · exact False.elim (Bool.noConfusion (atK.symm.trans (mark.1 k le)))
    · dsimp [k] at *;rw [if_neg (by omega)];exact Or.inl (by omega)
  · have near : r-z≤(h:Int) := by omega
    let k:=(r-z).toNat
    have loc : z+(k:Int)=r := by dsimp [k];omega
    have hr:=right.resolve_right (by omega)
    have atK:=Rule30FirstArrival.right_corner x law a k z (by rwa [loc])
      (fun w a b=>blank w (by dsimp [k] at *;omega) (by omega))
    by_cases le:k<h
    · exact False.elim (Bool.noConfusion (atK.symm.trans (mark.1 k le)))
    · dsimp [k] at *;rw [if_neg (by omega)];exact Or.inr (by omega)

theorem at_most_two (x : Nat→Int→Bool) (law : RuleLaw x) (a h n : Nat) (w : Int)
    (empty : ∀i:Nat,i<n→x a (w+(i:Int))=false) : fCount x a h w n≤2 := by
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
  have verts (i:Nat) (iN:i<n) (hit:yes (Fresh x a h (w+(i:Int)))=true) :
      if r-l≤2*(h:Int) then 2*(w+(i:Int))=l+r else w+(i:Int)=l+(h:Int) ∨ w+(i:Int)=r-(h:Int) := by
    have pos:Fresh x a h (w+(i:Int)) := (yes_iff _).mp hit
    exact shape x law a h l r (w+(i:Int)) (by dsimp [l];omega) (by dsimp [r];omega)
      (by rcases left with e|b; exact Or.inr (by dsimp [l];omega); exact Or.inl b)
      (by rcases right with e|b; exact Or.inr (by dsimp [r];omega); exact Or.inl b) clear pos
  by_cases size : r-l≤2*(h:Int)
  · have b:=point_bound (fun i:Nat=>yes (Fresh x a h (w+(i:Int)))) n
      (((l+r)/2-w).toNat) (((l+r)/2-w).toNat) (by
        intro i hi b
        have v:=verts i hi b
        rw [if_pos size] at v
        exact Or.inl (by omega))
    exact Nat.le_trans b (by split <;> decide)
  · have b:=point_bound (fun i:Nat=>yes (Fresh x a h (w+(i:Int)))) n
      ((l+(h:Int)-w).toNat) ((r-(h:Int)-w).toNat) (by
        intro i hi b
        have v:=verts i hi b
        rw [if_neg size] at v
        omega)
    exact Nat.le_trans b (by split <;> decide)

/-- In a bounded initial gap narrower than two expanding light cones only
its midpoint can fire for the first time. -/
theorem at_most_one (x : Nat→Int→Bool) (law : RuleLaw x) (a h g : Nat) (c : Int)
    (small:g≤2*h) (l:x a c=true) (r:x a (c+(g:Int))=true)
    (clear:∀z:Int,c<z→z<c+(g:Int)→x a z=false) : fCount x a h c g≤1 := by
  change total _ g≤1
  have bound:=point_bound (fun i:Nat=>yes (Fresh x a h (c+(i:Int)))) g (g/2) (g/2) (by
    intro i hi hit
    have v:=shape x law a h c (c+(g:Int)) (c+(i:Int)) (by omega) (by omega)
      (Or.inl l) (Or.inl r) clear ((yes_iff _).mp hit)
    rw [if_pos (by omega)] at v
    exact Or.inl (by omega))
  simpa using bound

end Rule30GapBudget
#print axioms Rule30GapBudget.shape
#print axioms Rule30GapBudget.at_most_two
#print axioms Rule30GapBudget.at_most_one
