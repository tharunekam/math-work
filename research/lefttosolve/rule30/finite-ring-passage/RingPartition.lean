prelude
import RingCountSum

namespace Rule30RingCount

theorem sum_agree (n:Nat) (f g:Nat→Nat) (eq:∀i,i<n→f i=g i) :
    sumFirst n f=sumFirst n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst,sumFirst,eq 0 (by omega)]
    exact congrArg _ (ih _ _ (fun i hi=>eq (i+1) (by omega)))

/-- Traversing the same full binary cube by its last coordinate. -/
theorem count_snoc (n:Nat) (f:List Bool→Nat) :
    countWords (n+1) f =
    countWords n (fun w=>f (w++[false])) + countWords n (fun w=>f (w++[true])) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have l:=ih (fun w=>f (false::w))
    have r:=ih (fun w=>f (true::w))
    rw [countWords]
    rw [l,r]
    conv => rhs; rw [countWords,countWords]
    simp only [List.cons_append]
    omega

/-- Count every binary word by its last true bit, including the single
word with no true bit. No binary position is identified under rotation. -/
theorem last_true_sum (n:Nat) (f:List Bool→Nat) :
    countWords n f = f (List.replicate n false) + sumFirst n (fun j=>
      countWords (n-(j+1)) (fun w=>f (w++true::List.replicate j false))) := by
  induction n generalizing f with
  | zero => simp [countWords,sumFirst]
  | succ n ih =>
    rw [count_snoc,ih (fun w=>f (w++[false])),sumFirst]
    have t:=sum_agree n
      (fun j=>countWords (n-(j+1)) (fun w=>f ((w++true::List.replicate j false)++[false])))
      (fun j=>countWords (n+1-(j+1+1)) (fun w=>f (w++true::List.replicate (j+1) false))) (by
        intro j hj
        rw [show n+1-(j+1+1)=n-(j+1) by omega]
        apply congr_words
        intro w _
        simp only [List.append_assoc,List.cons_append,List.replicate_succ'])
    rw [t,List.replicate_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,List.replicate_zero]
    omega

end Rule30RingCount
#print axioms Rule30RingCount.count_snoc
#print axioms Rule30RingCount.last_true_sum
