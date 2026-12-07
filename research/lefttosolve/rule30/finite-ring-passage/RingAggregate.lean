prelude
import RingPartition
import RingLabels

namespace Rule30RingCount
open Rule30RingOverlap (exceptional)

/-- A labeled-row property with the two physical boundary conditions and
the finite cyclic Rule 30 fiber test has the exact exceptional binomial count. -/
theorem count_by_fibers (n k:Nat) (kp:0<k) (kn:k≤n) (score:List Bool→Prop)
    (dark_:∀w,¬score (true::w)) (zero_:∀m,score (false::List.replicate m false))
    (accept_:∀d w,0<d→d<n→w.length=n-d-1→(score (encode d w) ↔ accepts n k d w)) :
    countWords n (fun w=>indicator (score w))=2^(n-k)+indicator (exceptional n<k) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [countWords]
    have zeroCount (j:Nat) : countWords j (fun _=>0)=0 := by
      induction j with
      | zero => rfl
      | succ j ih => simp [countWords,ih]
    have dark:=congr_words m (fun w=>indicator (score (true::w))) (fun _=>0)
      (by intro w _;simp [indicator,dark_ w])
    rw [dark,zeroCount,Nat.add_zero,last_true_sum]
    have empty_:score (false::List.replicate m false) := zero_ m
    rw [show indicator (score (false::List.replicate m false))=1 by simp [indicator,empty_]]
    have pieces:=sum_agree m
      (fun j=>countWords (m-(j+1)) (fun w=>indicator (score (false::(w++true::List.replicate j false)))))
      (fun j=>contribution (m+1) k (j+1)) (by
        intro j jm
        unfold contribution
        rw [show m+1-(j+1)-1=m-(j+1) by omega]
        apply congr_words
        intro w len
        apply congrArg indicator
        apply propext
        exact accept_ (j+1) w (by omega) (by omega) (by omega))
    rw [pieces]
    exact white_count (m+1) k kp kn

end Rule30RingCount
#print axioms Rule30RingCount.count_by_fibers
