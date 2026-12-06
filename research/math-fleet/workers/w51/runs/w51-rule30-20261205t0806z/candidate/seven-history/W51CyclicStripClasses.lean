import W51SparseWhiteExtremal

/-! Cyclic classes in a finite driven strip. On each edge, either its
natural rank drops or its class advances by one modulo a positive
multiple of the center period. A single masked output per class then
contradicts the masked Jen obstruction for the singleton. This is a
per-component version of Rule30PrizeKit's d-fold repetition argument
in Rule30StratifiedStripCertificates. -/
namespace W51.CyclicStripClasses
open W51.SevenHistory W51.SparseWhiteExtremal

/-- The well-founded natural rank stabilizes along every infinite path.
This proof is the rank descent argument from W51.RankClock. -/
theorem stable_rank (r : Nat → Nat) (down : ∀ t, r (t+1)≤r t) :
    ∃ A, ∀ n, r (A+n)=r A := by
  have descend (k : Nat) : ∀ t, r t=k → ∃ A, ∀ n, r (A+n)=r A := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t value
      by_cases lower : ∃ j, r (t+j)<k
      · obtain ⟨j,lt⟩ := lower
        exact ih _ lt (t+j) rfl
      · refine ⟨t, fun n => ?_⟩
        have upper (j : Nat) : r (t+j)≤r t := by
          induction j with
          | zero => exact Nat.le_refl _
          | succ j prior => exact Nat.le_trans (down (t+j)) prior
        have hi := upper n
        have lo : ¬r (t+n)<k := fun h => lower ⟨n,h⟩
        omega
  exact descend (r 0) 0 rfl

/-- The modulus can depend on the recurrent component reached by this
path. No choice of a common multiple for all components is needed. -/
theorem cyclic_readout (rank sector modulus : Nat → Nat) (label : Nat → Nat → Bool)
    (observed : Nat → Bool) (good : ∀ t, rank (t+1)<rank t ∨
      (rank (t+1)=rank t ∧ sector t<modulus (rank t) ∧
       sector (t+1)=(sector t+1)%modulus (rank t) ∧
       observed t=label (rank t) (sector t))) :
    ∃ A, 0<modulus (rank A) ∧ ∀ n, observed (A+n+modulus (rank A))=observed (A+n) := by
  obtain ⟨A,stays⟩ := stable_rank rank (fun t =>
    (good t).elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1))
  have same (n : Nat) : sector (A+n)<modulus (rank A) ∧
      sector (A+n+1)=(sector (A+n)+1)%modulus (rank A) ∧
      observed (A+n)=label (rank A) (sector (A+n)) := by
    rcases good (A+n) with lt | eq
    · have v := stays n
      have w := stays (n+1)
      rw [show A+(n+1)=A+n+1 by omega] at w
      omega
    · simpa only [stays n] using eq.2
  have phase (n : Nat) : sector (A+n)=(sector A+n)%modulus (rank A) := by
    induction n with
    | zero =>
      simpa only [Nat.add_zero] using (Nat.mod_eq_of_lt (same 0).1).symm
    | succ n ih =>
      simpa only [Nat.mod_add_mod,Nat.add_assoc] using
        ((same n).2.1.trans (congrArg (fun j => (j+1)%modulus (rank A)) ih))
  refine ⟨A,by have h := (same 0).1; omega,?_⟩
  intro n
  let m := modulus (rank A)
  change observed (A+n+m)=observed (A+n)
  rw [Nat.add_assoc,(same (n+m)).2.2,(same n).2.2,phase (n+m),phase n,
    ←Nat.add_assoc,Nat.add_mod_right]

theorem clock_multiple (s : Nat → Int → Bool) (T P k t : Nat) (late : T≤t)
    (per : ∀ t, T≤t → s (t+P) 0=s t 0) :
    s (t+P*k) 0=s t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,per (t+P*k) (by omega)]
    exact ih

theorem excludes (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (clock : ∀ t, T≤t → s (t+P) 0=s t 0)
    (rank sector mult : Nat → Nat) (label : Nat → Nat → Bool)
    (good : ∀ t, rank (t+1)<rank t ∨
      (rank (t+1)=rank t ∧ sector t<P*mult (rank t) ∧
       sector (t+1)=(sector t+1)%(P*mult (rank t)) ∧
       (s (T+t) 0 || s (T+t) 1)=label (rank t) (sector t))) : False := by
  obtain ⟨A,pos,mask⟩ := cyclic_readout rank sector (fun k => P*mult k) label
    (fun t => s (T+t) 0 || s (T+t) 1) good
  let m := P*mult (rank A)
  have per (t : Nat) (late : T+A≤t) : s (t+m) 0=s t 0 :=
    clock_multiple s T P (mult (rank A)) t (by omega) clock
  obtain ⟨v,late,off,miss⟩ := different_white s start update (T+A) m pos per
  let n := v-(T+A)
  have time : T+(A+n)=v := by dsimp only [n]; omega
  have obs := mask n
  change (s (T+(A+n+m)) 0 || s (T+(A+n+m)) 1)=(s (T+(A+n)) 0 || s (T+(A+n)) 1) at obs
  rw [←Nat.add_assoc,time,(per v (by omega)).trans off,off,Bool.false_or,Bool.false_or] at obs
  exact miss obs

#print axioms stable_rank
#print axioms cyclic_readout
#print axioms clock_multiple
#print axioms excludes
end W51.CyclicStripClasses
