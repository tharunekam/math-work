import W51Word13Certificate

namespace W51.Word13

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

/-- Every infinite trajectory driven by the eleven-phase center word
eventually forces the *western* neighbor to one of two periodic words. -/
theorem synchronized (x : Nat → Nat) (outside : Nat → Bool) (bound : ∀ t, x t<64)
    (update : ∀ t, x (t+1)=step (phaseBit (t%11)) (outside t) (x t)) :
    ∃ T c, c<2 ∧ ∀ n, left ((T+n)%11) (x (T+n)) = (pattern c).testBit ((T+n)%11) := by
  let r := fun t : Nat => rank (t%11) (x t)
  let c := fun t : Nat => kind (t%11) (x t)
  have good (t : Nat) : r (t+1)<r t ∨
      (r (t+1)=r t ∧ c (t+1)=c t ∧ c t<2 ∧
        left (t%11) (x t)=(pattern (c t)).testBit (t%11)) := by
    have h := checked (t%11) (x t) (Nat.mod_lt _ (by decide)) (bound t) (outside t)
    simpa only [Good,r,c,← update t,show successor (t%11)=(t+1)%11 by unfold successor; omega] using h
  obtain ⟨T,stays⟩ := stabilize r (fun t => (good t).elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1))
  have fixed (n : Nat) : c (T+n+1)=c (T+n) ∧ c (T+n)<2 ∧
      left ((T+n)%11) (x (T+n))=(pattern (c (T+n))).testBit ((T+n)%11) := by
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

#print axioms synchronized
end W51.Word13
