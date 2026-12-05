import W51CoverageKernel
import Rule30Gap16Spacetime

/-! Interpret each bit of the forward scan as an occurrence in the
singleton Rule 30 center column, with an exclusive upper time bound. -/

namespace W51.CenterCoverage.Physical

open W51.CenterCoverage W51.Gap16Packed.Spacetime

def atTime (t : Nat) := run t 0 initial

theorem next (t : Nat) : atTime (t+1)=tick t (atTime t) := by
  simpa only [atTime, Nat.zero_add, run] using run_add t 1 0 initial

theorem row_eq (t : Nat) : (atTime t).row=rows t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [next]; change rowStep (atTime t).row=rowStep (rows t); rw [ih]

private theorem shift_table : ∀ (w : Fin 128) (b : Bool),
    appendBit w.val b<128 ∧ (appendBit w.val b).testBit 6=b ∧
    ∀ j : Fin 6, (appendBit w.val b).testBit j.val=w.val.testBit (j.val+1) := by decide +kernel

theorem bounded (t : Nat) : (atTime t).history<128 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [next]
    exact (shift_table ⟨_,ih⟩ _).1

private theorem recent (A k : Nat) (hk : k≤7) (j : Nat) (hj : j<k) :
    (atTime (A+k)).history.testBit (7-k+j)=(rows (A+j)).testBit (A+j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [show A+(k+1)=(A+k)+1 by omega,next]
    let v := atTime (A+k)
    let b := v.row.testBit (A+k)
    change (appendBit v.history b).testBit (7-(k+1)+j)=_
    have tab := shift_table ⟨v.history,bounded (A+k)⟩ b
    by_cases e : j=k
    · subst j
      rw [show 7-(k+1)+k=6 by omega,tab.2.1]
      exact congrArg (fun n : Nat => n.testBit (A+k)) (row_eq (A+k))
    · let i := 7-(k+1)+j
      have low : i<6 := by dsimp [i]; omega
      have bshift := tab.2.2 ⟨i,low⟩
      change (appendBit v.history b).testBit i=_
      rw [bshift,show i+1=7-k+j by dsimp [i]; omega]
      exact ih (by omega) j (by omega)

theorem recent_seven (A j : Nat) (hj : j<7) :
    (atTime (A+7)).history.testBit j=(rows (A+j)).testBit (A+j) := by
  simpa only [Nat.sub_self,Nat.zero_add] using recent A 7 (by decide) j hj

private theorem same_tag {w v : Nat} {z b : Bool} : tag w z=tag v b ↔ w=v ∧ z=b := by
  cases z <;> cases b <;> simp [tag] <;> omega

private theorem low_eq {u v : Nat} (hu : u<128) (hv : v<128)
    (h : ∀ j, j<7 → u.testBit j=v.testBit j) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases short : j<7
  · exact h j short
  · have large : 128≤2^j := Nat.pow_le_pow_right Nat.zero_lt_two (show 7≤j by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu large),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv large)]

theorem seen_iff (T w : Nat) (z : Bool) :
    (atTime T).seen.testBit (tag w z)=true ↔
      ∃ t, 7≤t ∧ t<T ∧ (atTime t).history=w ∧ (rows t).testBit (t+1)=z := by
  induction T with
  | zero => simp [atTime,run,initial]
  | succ T ih =>
    rw [next]
    change (if T<7 then (atTime T).seen else (atTime T).seen |||
      2^(tag (atTime T).history ((atTime T).row.testBit (T+1)))).testBit (tag w z)=true ↔ _
    rw [row_eq]
    by_cases early : T<7
    · rw [if_pos early,ih]
      constructor <;> rintro ⟨t,bound,limit,h,cell⟩ <;> exact ⟨t,bound,by omega,h,cell⟩
    · rw [if_neg early,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,
          decide_eq_true_eq,same_tag]
      constructor
      · rintro (⟨t,bound,limit,h,cell⟩|⟨h,cell⟩)
        · exact ⟨t,bound,by omega,h,cell⟩
        · exact ⟨T,by omega,by omega,h,cell⟩
      · rintro ⟨t,bound,limit,h,cell⟩
        by_cases last : t=T
        · subst t; exact Or.inr ⟨h,cell⟩
        · exact Or.inl ⟨t,bound,by omega,h,cell⟩

/-- An observation is present by the cutoff exactly when its seven
center bits and subsequent eastern bit occur in the physical spacetime. -/
theorem observation (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : ∀ t i, s (t+1) i=xor (s t (i-1)) (s t i || s t (i+1)))
    (T w : Nat) (hw : w<128) (z : Bool) :
    (atTime T).seen.testBit (tag w z)=true ↔
    ∃ A, A+7<T ∧ (∀ j, j<7 → s (A+j) 0=w.testBit j) ∧ s (A+7) 1=z := by
  have c (t : Nat) : (rows t).testBit t=s t 0 := by simpa using physical s start update t t
  have e (t : Nat) : (rows t).testBit (t+1)=s t 1 := by
    have point : ((t+1 : Nat) : Int)-(t : Int)=1 := by omega
    simpa only [point] using physical s start update t (t+1)
  rw [seen_iff]
  constructor
  · rintro ⟨t,bound,limit,h,last⟩
    let A := t-7
    have eqt : A+7=t := by dsimp [A]; omega
    refine ⟨A,by omega,?_,?_⟩
    · intro j hj
      rw [←c,←recent_seven A j hj,eqt,h]
    · rw [eqt,←e,last]
  · rintro ⟨A,limit,h,last⟩
    refine ⟨A+7,by omega,limit,low_eq (bounded _) hw ?_,(e _).trans last⟩
    intro j hj
    exact (recent_seven A j hj).trans ((c _).trans (h j hj))

#print axioms atTime
#print axioms next
#print axioms row_eq
#print axioms bounded
#print axioms recent_seven
#print axioms seen_iff
#print axioms observation
end W51.CenterCoverage.Physical
