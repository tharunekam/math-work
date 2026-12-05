import Init

namespace W51.SpatialComplexity

/-- Number of indices strictly below n satisfying P. -/
noncomputable def count (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k+1 => count P k + @ite Nat (P k) (Classical.propDecidable _) 1 0

/-- A binary prefix tree grows by at least one at a level where every
occupied word extends and one occupied word has both children. -/
theorem count_growth (P Q : Nat → Prop) (n w : Nat) (hw : w<n)
    (extend : ∀ i, i<n → P i → Q (2*i) ∨ Q (2*i+1))
    (two : P w ∧ Q (2*w) ∧ Q (2*w+1)) : count P n+1≤count Q (2*n) := by
  classical
  have each (i : Nat) (bound : i<n) :
      (if P i then 1 else 0) + (if i=w then 1 else 0) ≤
      (if Q (2*i) then 1 else 0)+(if Q (2*i+1) then 1 else 0) := by
    by_cases yes : i=w
    · subst i; simp [two.1,two.2.1,two.2.2]
    · by_cases p : P i
      · rcases extend i bound p with a|a <;> simp [yes,p,a]
      · simp [yes,p]
  have sums (k : Nat) (hk : k≤n) :
      count P k+(if w<k then 1 else 0)≤count Q (2*k) := by
    induction k with
    | zero => simp [count]
    | succ k ih =>
      have before := ih (by omega)
      have add := each k (by omega)
      rw [show 2*(k+1)=2*k+1+1 by omega,count,count,count]
      by_cases rel : k=w
      · subst w
        rw [if_neg (Nat.lt_irrefl k)] at before
        rw [if_pos (rfl : k=k)] at add
        rw [if_pos (Nat.lt_succ_self k)]
        omega
      · rw [if_neg rel] at add
        by_cases lower : w<k
        · rw [if_pos lower] at before
          rw [if_pos (by omega : w<k+1)]
          omega
        · rw [if_neg lower] at before
          rw [if_neg (by omega : ¬w<k+1)]
          omega
  simpa only [if_pos hw] using sums n (Nat.le_refl n)

/-- Both values occur cofinally in an aperiodic Boolean sequence. -/
theorem both_cofinal (b : Nat → Bool)
    (non : ¬∃ A p : Nat, 0<p ∧ ∀ t, A≤t → b (t+p)=b t) (z : Bool) :
    ∀ T, ∃ t, T≤t ∧ b t=z := by
  intro T
  apply Classical.byContradiction
  intro absent
  apply non
  refine ⟨T,1,by decide,fun t ht => ?_⟩
  have a : b t≠z := fun h => absent ⟨t,ht,h⟩
  have c : b (t+1)≠z := fun h => absent ⟨t+1,by omega,h⟩
  cases f : b t <;> cases g : b (t+1) <;> cases z <;> simp_all

#print axioms count_growth
#print axioms both_cofinal
end W51.SpatialComplexity
