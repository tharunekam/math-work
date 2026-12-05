module
public import CongruenceGap
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section
namespace A154258.Gaps
open Function

theorem state_iterate {α : Type*} (u : Nat → α) (f : α → α)
    (next : ∀ n, u (n+1)=f (u n)) (r m : Nat) : u (r+m)=f^[m] (u r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    change u ((r+m)+1)=f^[m+1] (u r)
    rw [next,ih,Function.iterate_succ_apply']

theorem phase_period {α : Type*} [Finite α] (u : Nat → α) (f : α → α)
    (inj : Injective f) (next : ∀ n, u (n+1)=f (u n)) (r : Nat) :
    ∃ d > 0, ∀ i j, u (r+6*i)=u (r+6*j) ↔ i%d=j%d := by
  let g := f^[6]
  let d := minimalPeriod g (u r)
  have hd : 0 < d := minimalPeriod_pos_of_mem_periodicPts ((inj.iterate 6).mem_periodicPts (u r))
  refine ⟨d,hd,?_⟩
  intro i j
  have value (n : Nat) : u (r+6*n)=g^[n] (u r) := by
    rw [state_iterate u f next,Function.iterate_mul]
  rw [value i,value j]
  have near := iterate_eq_iterate_iff_of_lt_minimalPeriod (f := g) (x := u r)
    (m := i%d) (n := j%d) (Nat.mod_lt i hd) (Nat.mod_lt j hd)
  simpa only [d,iterate_mod_minimalPeriod_eq] using near

theorem layer_of_two_states {α : Type*} (u : Nat → α) (P : α → Prop) {d : Nat} (hd : 0 < d)
    (cycle : ∀ i j, u i=u j ↔ i%d=j%d)
    (few : ∀ i, P (u i) → ∃ v, ∀ j, P (u j) → u j=u i ∨ u j=v) :
    ∃ l : Layer, ∀ n, l.safe n ↔ ¬P (u n) := by
  classical
  by_cases hit : ∃ i, P (u i)
  · obtain ⟨i,hi⟩ := hit
    obtain ⟨v,limit⟩ := few i hi
    obtain ⟨j,hj,all⟩ : ∃ j, P (u j) ∧ ∀ n, P (u n) → u n=u i ∨ u n=u j := by
      by_cases other : ∃ j, P (u j) ∧ u j ≠ u i
      · obtain ⟨j,hj,different⟩ := other
        have eqv := (limit j hj).resolve_left different
        exact ⟨j,hj,fun n hn => (limit n hn).imp_right (fun h => h.trans eqv.symm)⟩
      · refine ⟨i,hi,?_⟩
        intro n hn
        by_cases e : u n=u i
        · exact Or.inl e
        · exact (other ⟨n,hn,e⟩).elim
    refine ⟨⟨d,hd,some (i,j)⟩,?_⟩
    intro n
    change (n%d ≠ i%d ∧ n%d ≠ j%d) ↔ ¬P (u n)
    constructor
    · intro free hn
      exact (all n hn).elim (fun e => free.1 ((cycle n i).mp e))
        (fun e => free.2 ((cycle n j).mp e))
    · intro free
      exact ⟨fun e => free (((cycle n i).mpr e).symm ▸ hi),
        fun e => free (((cycle n j).mpr e).symm ▸ hj)⟩
  · refine ⟨⟨d,hd,none⟩,?_⟩
    intro n
    exact ⟨fun _ hn => hit ⟨n,hn⟩,fun _ => True.intro⟩

end A154258.Gaps
#print axioms A154258.Gaps.phase_period
#print axioms A154258.Gaps.layer_of_two_states
