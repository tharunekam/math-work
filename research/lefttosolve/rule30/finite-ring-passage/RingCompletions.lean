prelude
import RingOverlap
import Init.Data.List.Lemmas

namespace Rule30RingCount
open Rule30RingOverlap (black compatible)

/-- Count accepted binary words by traversing their full binary choice tree. -/
def countWords : Nat → (List Bool→Nat) → Nat
  | 0, score => score []
  | n+1,score => countWords n (fun w=>score (false::w)) + countWords n (fun w=>score (true::w))

noncomputable def indicator (P : Prop) : Nat := by classical exact if P then 1 else 0

theorem congr_words (n:Nat) (f g:List Bool→Nat) (eq:∀w,w.length=n→f w=g w) :
    countWords n f=countWords n g := by
  induction n generalizing f g with
  | zero => exact eq [] rfl
  | succ n ih =>
    rw [countWords,countWords]
    have l:=ih (fun w=>f (false::w)) (fun w=>g (false::w)) (fun w len=>eq _ (by simp [len]))
    have r:=ih (fun w=>f (true::w)) (fun w=>g (true::w)) (fun w len=>eq _ (by simp [len]))
    rw [l,r]

private theorem zero_words (n : Nat) : countWords n (fun _=>0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countWords,ih]

private theorem all_words (n : Nat) : countWords n (fun _=>1)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countWords,ih,Nat.pow_succ];omega

/-- Match all available positions up to the requested prefix length. -/
def matchPrefix : Nat → (Nat→Bool) → List Bool → Prop
  | 0,_,_ => True
  | _+1,_,[] => True
  | k+1,f,b::w => b=f 0 ∧ matchPrefix k (fun j=>f (j+1)) w

theorem free_count (n k : Nat) (f:Nat→Bool) :
    countWords n (fun w=>indicator (matchPrefix k f w))=2^(n-k) := by
  classical
  induction n generalizing k f with
  | zero => cases k <;> simp [countWords,indicator,matchPrefix]
  | succ n ih =>
    cases k with
    | zero =>
      change countWords (n+1) (fun _=>indicator True)=2^((n+1)-0)
      simpa [indicator] using all_words (n+1)
    | succ k =>
      rw [countWords]
      cases b:f 0 with
      | false =>
        have no:=congr_words n (fun w=>indicator (matchPrefix (k+1) f (true::w))) (fun _=>0)
          (fun _ _=>by simp [matchPrefix,b,indicator])
        have yes_:=congr_words n (fun w=>indicator (matchPrefix (k+1) f (false::w)))
          (fun w=>indicator (matchPrefix k (fun i=>f (i+1)) w)) (fun _ _=>by simp [matchPrefix,b])
        rw [no,yes_,zero_words,ih,Nat.add_zero]
        congr 1 <;> omega
      | true =>
        have no:=congr_words n (fun w=>indicator (matchPrefix (k+1) f (false::w))) (fun _=>0)
          (fun _ _=>by simp [matchPrefix,b,indicator])
        have yes_:=congr_words n (fun w=>indicator (matchPrefix (k+1) f (true::w)))
          (fun w=>indicator (matchPrefix k (fun i=>f (i+1)) w)) (fun _ _=>by simp [matchPrefix,b])
        rw [no,yes_,zero_words,ih,Nat.zero_add]
        congr 1 <;> omega

/-- For fixed eastern distance d, the n−d−1 remaining physical bits
are indexed from west to east. The checked western prefix fixes the first
min(k−1,n−d−1); any remaining constraint falls on the eastern block. -/
noncomputable def accepts (n k d : Nat) (w:List Bool) : Prop :=
  matchPrefix (k-1) (fun i=>decide (i+1=d ∨ (d<i+1 ∧ (i+1)%2=1))) w ∧
    (n<d+k → compatible n k d)

noncomputable def contribution (n k d : Nat) :=
  countWords (n-d-1) (fun w=>indicator (accepts n k d w))

theorem count_distance (n k d : Nat) (kp:0<k) (_dp:0<d) (_dn:d<n) :
    contribution n k d =
      (if d+k≤n then 2^(n-d-k) else indicator (compatible n k d)) := by
  classical
  let f:=fun i:Nat=>decide (i+1=d ∨ (d<i+1 ∧ (i+1)%2=1))
  by_cases disjoint:d+k≤n
  · rw [if_pos disjoint]
    have r:=congr_words (n-d-1) (fun w=>indicator (accepts n k d w))
      (fun w=>indicator (matchPrefix (k-1) f w)) (fun w _=>by
        simp [accepts,show ¬n<d+k by omega,f])
    change countWords _ _=_
    rw [r,free_count]
    congr 1 <;> omega
  · rw [if_neg disjoint]
    by_cases ok:compatible n k d
    · have r:=congr_words (n-d-1) (fun w=>indicator (accepts n k d w))
        (fun w=>indicator (matchPrefix (k-1) f w)) (fun w _=>by simp [accepts,ok,f])
      change countWords _ _=_
      rw [r,free_count,show n-d-1-(k-1)=0 by omega]
      simp [indicator,ok]
    · have r:=congr_words (n-d-1) (fun w=>indicator (accepts n k d w)) (fun _=>0)
        (fun _ _=>by simp [accepts,indicator,ok,show n<d+k by omega])
      change countWords _ _=_
      rw [r,zero_words]
      simp [indicator,ok]

end Rule30RingCount
#print axioms Rule30RingCount.free_count
#print axioms Rule30RingCount.count_distance
