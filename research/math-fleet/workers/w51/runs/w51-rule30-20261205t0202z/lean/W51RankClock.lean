import Init

namespace W51.RankClock

private theorem stabilize (r : Nat → Nat) (down : ∀t, r (t+1)≤r t) :
    ∃ T, ∀ n, r (T+n)=r T := by
  have search (k : Nat) : ∀ a, r a=k → ∃ T, ∀ n, r (T+n)=r T := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a atRank
      by_cases lower : ∃ m, r (a+m)<k
      · obtain ⟨m,hm⟩ := lower
        exact ih _ hm (a+m) rfl
      · refine ⟨a,fun n => ?_⟩
        have top (v : Nat) : r (a+v)≤r a := by
          induction v with
          | zero => exact Nat.le_refl _
          | succ v ih => exact Nat.le_trans (down (a+v)) ih
        have upper := top n
        have ge : ¬r (a+n)<k := fun h => lower ⟨n,h⟩
        omega
  exact search (r 0) 0 rfl

/-- A finite-rank transition system with fixed labels on every rank-preserving
edge eventually follows one prediction function forever. -/
theorem eventual {r c : Nat → Nat} {observed : Nat → Bool} {predict : Nat → Nat → Bool}
    {limit : Nat} (good : ∀ t, r (t+1)<r t ∨
      (r (t+1)=r t ∧ c (t+1)=c t ∧ c t<limit ∧ observed t=predict (c t) t)) :
    ∃ T k, k<limit ∧ ∀ n, observed (T+n)=predict k (T+n) := by
  obtain ⟨T,stays⟩ := stabilize r (fun t => (good t).elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1))
  have fixed (n : Nat) : c (T+n+1)=c (T+n) ∧ c (T+n)<limit ∧
      observed (T+n)=predict (c (T+n)) (T+n) := by
    obtain drop | h := good (T+n)
    · have a := stays n
      have b := stays (n+1)
      rw [show T+(n+1)=T+n+1 by omega] at b
      omega
    · exact h.2
  have mode (n : Nat) : c (T+n)=c T := by
    induction n with
    | zero => rfl
    | succ n ih => exact (fixed n).1.trans ih
  refine ⟨T,c T,(fixed 0).2.1,fun n => ?_⟩
  simpa only [mode n] using (fixed n).2.2

#print axioms eventual
end W51.RankClock
