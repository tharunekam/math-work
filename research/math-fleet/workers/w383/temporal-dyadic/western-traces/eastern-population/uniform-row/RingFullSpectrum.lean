prelude
import RingAfterWrap
import RingBlackCounts

namespace Rule30RingCount
open Rule30RingOverlap (exceptional)

private theorem shorten {w:List Bool} {l k:Nat} (lk:l≤k) (yes_:white k w) : white l w :=
  fun t ht=>yes_ t (by omega)

private theorem false_true (k:Nat) (w:List Bool) (kp:0<k) : ¬white k (true::w) := by
  intro yes_
  have on:=yes_ 0 kp
  simp [ringRow,letter] at on

private theorem one_vacuum (n:Nat) :
    countWords n (fun w=>indicator (w=List.replicate n false))=1 := by
  have zeroCount (j:Nat) : countWords j (fun _=>0)=0 := by
    induction j with
    | zero=>rfl
    | succ j ih=>simp [countWords,ih]
  induction n with
  | zero=>simp [countWords,indicator]
  | succ n ih=>
    rw [countWords]
    have yes_:=congr_words n (fun w=>indicator (false::w=List.replicate (n+1) false))
      (fun w=>indicator (w=List.replicate n false)) (by intro _ _;simp [List.replicate_succ])
    have no:=congr_words n (fun w=>indicator (true::w=List.replicate (n+1) false))
      (fun _=>0) (by intro _ _;simp [List.replicate_succ,indicator])
    rw [yes_,no,ih,zeroCount]

theorem tail_odd (n k:Nat) (odd:n%2=1) (nk:n<k) (w:List Bool) (len:w.length=n) :
    white k w ↔ w=List.replicate n false := by
  constructor
  · intro all_
    cases w with
    | nil=>simp at len;omega
    | cons b q=>
      cases b with
      | true=>exact False.elim (false_true _ q (by omega) all_)
      | false=>
        change q.length+1=n at len
        rcases exhaustive q with vac|⟨d,v,dp,dn,width,eq⟩
        · rwa [←len]
        · rw [eq] at all_
          exact False.elim ((code_odd_ends n d v odd dp (by omega) (by omega)) (shorten (by omega) all_))
  · intro eq
    rw [eq];exact white_vac _ _

theorem tail_even (n k:Nat) (even:n%2=0) (np:0<n) (nk:n≤k) (w:List Bool) (len:w.length=n) :
    white k w ↔ white n w := by
  constructor
  · exact shorten nk
  · intro all_
    cases w with
    | nil=>simp at len;omega
    | cons b q=>
      cases b with
      | true=>exact False.elim (false_true _ q np all_)
      | false=>
        change q.length+1=n at len
        rcases exhaustive q with vac|⟨d,v,dp,dn,width,eq⟩
        · rw [vac];exact white_vac _ _
        · rw [eq] at all_ ⊢
          exact code_even_continues n d v even dp (by omega) (by omega) all_ k

theorem white_after_wrap (n k:Nat) (np:0<n) (nk:n<k) :
    countWords n (fun w=>indicator (white k w))=if n%2=0 then 2 else 1 := by
  by_cases even:n%2=0
  · rw [if_pos even]
    have eq:=congr_words n (fun w=>indicator (white k w)) (fun w=>indicator (white n w))
      (fun w len=>congrArg indicator (propext (tail_even n k even np (by omega) w len)))
    rw [eq,trajectory_white_count n n np (Nat.le_refl n)]
    simp [exceptional,even,indicator,show n/2<n by omega]
  · have eq:=congr_words n (fun w=>indicator (white k w)) (fun w=>indicator (w=List.replicate n false))
      (fun w len=>congrArg indicator (propext (tail_odd n k (by omega) nk w len)))
    rw [if_neg even,eq,one_vacuum]

private theorem initial (n:Nat) (np:0<n) :
    countWords n (fun w=>indicator (firstBlack 0 w))=2^(n-1) := by
  have eq:=congr_words n (fun w=>indicator (firstBlack 0 w)) (fun w=>indicator (allBlack 1 w)) (by
    intro w _
    have yes_:white 0 w:=fun t h=>by omega
    apply congrArg indicator
    apply propext
    constructor
    · intro h t ht
      rw [show t=0 by omega]
      exact h.2
    · intro h
      exact ⟨yes_,h 0 (by decide)⟩)
  rw [eq,trajectory_black_count n 1 (by omega)]

/-- Complete first-black histogram for finite rings, including the
initial tick, the circuit tick n and every strictly later tick. -/
theorem all_first_black_counts (n h:Nat) (np:0<n) :
    countWords n (fun w=>indicator (firstBlack h w)) =
    if h<n then 2^(n-1-h)-indicator (h=exceptional n)
    else indicator (h=n ∧ n%2=1 ∧ 5≤n) := by
  by_cases small:h<n
  · rw [if_pos small]
    by_cases zero:h=0
    · subst h
      rw [initial n np]
      have pos:0<exceptional n:=by unfold exceptional;split <;> omega
      simp [indicator,show 0≠exceptional n by omega]
    · exact trajectory_first_count n h (by omega) small
  · rw [if_neg small]
    have balance:=first_add_next n h
    rw [white_after_wrap n (h+1) np (by omega)] at balance
    by_cases eq:h=n
    · subst h
      rw [trajectory_white_count n n np (Nat.le_refl n)] at balance
      by_cases even:n%2=0
      · simp [exceptional,even,indicator,show n/2<n by omega] at balance ⊢
        omega
      · have odd:n%2=1:=by omega
        have cut:(2*((n+1)/4)+1<n) ↔ 5≤n:=by omega
        simp [exceptional,odd,indicator,cut] at balance ⊢
        split at balance <;> split <;> omega
    · rw [white_after_wrap n h np (by omega)] at balance
      rw [show indicator (h=n ∧ n%2=1 ∧ 5≤n)=0 by simp [indicator,eq]]
      omega

end Rule30RingCount
#print axioms Rule30RingCount.tail_odd
#print axioms Rule30RingCount.tail_even
#print axioms Rule30RingCount.white_after_wrap
#print axioms Rule30RingCount.all_first_black_counts
