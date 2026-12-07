import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! Uniform spatial recurrence of a sideways carpet with a preperiodic
temporal boundary. There are three possible symbols per observed tick
after one sideways step. The symbol where the inner column is black
forgets the outer one, as in the sponsor's Rule30SidewaysAttractors.
The entire temporal prehistory is retained in the spatial repetition. -/
namespace W51.SponsorTemporalSpatialPeriod

open Ruliology.CellularAutomata.Rule30ZeroBoundary (recon recon_two zrow history_eq_recon)

private theorem finite_repeat : ∀ (n : Nat) (xs : List Nat), xs.length=n →
    ∀ f : Nat → Nat, (∀ i, i≤n → f i∈xs) → ∃ i j, i<j ∧ j≤n ∧ f i=f j
  | 0, xs, len, f, mem => by
    have first := mem 0 (Nat.le_refl _)
    have empty : xs=[] := List.length_eq_zero_iff.mp len
    simp [empty] at first
  | n+1, xs, len, f, mem => by
    by_cases again : ∃ i, i≤n ∧ f 0=f (i+1)
    · obtain ⟨i,small,same⟩ := again
      exact ⟨0,i+1,by omega,by omega,same⟩
    · have first := mem 0 (Nat.zero_le _)
      have size : (xs.erase (f 0)).length=n := by rw [List.length_erase_of_mem first,len]; omega
      have next (i : Nat) (le : i≤n) : f (i+1)∈xs.erase (f 0) := by
        have ne : f (i+1)≠f 0 := fun eq => again ⟨i,le,eq.symm⟩
        exact (List.mem_erase_of_ne ne).mpr (mem _ (by omega))
      obtain ⟨i,j,lt,hi,e⟩ := finite_repeat n _ size (fun t => f (t+1)) next
      exact ⟨i+1,j+1,by omega,by omega,e⟩

private def digit (b c : Bool) : Nat := if b then 2 else c.toNat

private theorem digit_lt (b c : Bool) : digit b c<3 := by cases b <;> cases c <;> decide
private theorem first_eq {b c v w : Bool} (e : digit b c=digit v w) : b=v := by
  cases b <;> cases c <;> cases v <;> cases w <;> first | rfl | contradiction
private theorem quiet_eq {c w : Bool} (e : digit false c=digit false w) : c=w := by
  cases c <;> cases w <;> first | rfl | contradiction

private def pack (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 3*pack g n + g n

private theorem packed_lt (g : Nat → Nat) (small : ∀ t, g t<3) (n : Nat) : pack g n<3^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih => have d := small n; rw [pack,Nat.pow_succ]; omega

private theorem packed_eq {g h : Nat → Nat} (sg : ∀ t,g t<3) (sh : ∀ t,h t<3) :
    ∀ n, pack g n=pack h n → ∀ t, t<n → g t=h t
  | 0, _, _, lt => by omega
  | n+1, eq, t, lt => by
    have a := sg n
    have b := sh n
    simp only [pack] at eq
    by_cases same : t=n
    · subst t; omega
    · exact packed_eq sg sh n (by omega) t (by omega)

private theorem extend {f g : Nat → Bool} {T p : Nat} (positive : 0<p)
    (pf : ∀ t, T≤t → f (t+p)=f t) (pg : ∀ t, T≤t → g (t+p)=g t)
    (word : ∀ t, t<T+p → f t=g t) (t : Nat) : f t=g t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases inWord : t<T+p
    · exact word t inWord
    · have back := ih (t-p) (by omega)
      have pos : T≤t-p := by omega
      have offset : t-p+p=t := by omega
      exact (offset ▸ pf (t-p) pos).trans (back.trans (offset ▸ pg (t-p) pos).symm)

theorem temporal {a : Nat → Bool} {T p : Nat} (clock : ∀ t, T≤t → a (t+p)=a t) :
    ∀ k t, T≤t → recon a k (t+p)=recon a k t
  | 0, _, _ => rfl
  | 1, t, late => clock t late
  | k+2, t, late => by
    rw [recon_two,recon_two,show t+p+1=t+1+p by omega,temporal clock (k+1) (t+1) (by omega),
      temporal clock (k+1) t late,temporal clock k t late]

/-- A single repeated pair yields a spatial period simultaneously for
every time, including times before the temporal clock begins. -/
theorem spatial_tail {a : Nat → Bool} {T p : Nat} (positive : 0<p)
    (clock : ∀ t, T≤t → a (t+p)=a t) :
    ∃ i j, 0<i ∧ i<j ∧ j≤3^(T+p)+1 ∧ ∀ k t, recon a (i+k) t=recon a (j+k) t := by
  let g := fun d t => digit (recon a (d+1) t) (recon a (d+2) t)
  let C := 3^(T+p)
  have small d t : g d t<3 := digit_lt _ _
  let f := fun d => pack (g d) (T+p)
  have inside (d : Nat) (_ : d≤C) : f d∈List.range C := List.mem_range.mpr (packed_lt _ (small d) _)
  obtain ⟨i,j,lt,hi,e⟩ := finite_repeat C (List.range C) List.length_range f inside
  have digits := packed_eq (small i) (small j) (T+p) e
  have b (t : Nat) : recon a (i+1) t=recon a (j+1) t :=
    extend positive (temporal clock (i+1)) (temporal clock (j+1)) (fun t ht => first_eq (digits t ht)) t
  have c (t : Nat) : recon a (i+2) t=recon a (j+2) t := by
    apply extend positive (temporal clock (i+2)) (temporal clock (j+2)) _ t
    intro u inWord
    have same := digits u inWord
    change digit (recon a (i+1) u) (recon a (i+2) u)=digit (recon a (j+1) u) (recon a (j+2) u) at same
    cases left : recon a (i+1) u with
    | false =>
      have right := (b u).symm.trans left
      rw [left,right] at same
      exact quiet_eq same
    | true =>
      have right := (b u).symm.trans left
      simp only [recon_two a i,recon_two a j,left,right,b (u+1),Bool.true_or]
  have tails (k : Nat) : (∀ t, recon a (i+1+k) t=recon a (j+1+k) t) ∧
      (∀ t, recon a (i+1+k+1) t=recon a (j+1+k+1) t) := by
    induction k with
    | zero => exact ⟨b,c⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      intro t
      change recon a (i+1+k+2) t=recon a (j+1+k+2) t
      rw [recon_two a (i+1+k),recon_two a (j+1+k),ih.2 (t+1),ih.2 t,ih.1 t]
  exact ⟨i+1,j+1,by omega,by omega,by dsimp [C] at hi; omega,fun k => (tails k).1⟩

theorem wall_clock_carpet (L : Nat → Bool) (T p : Nat) (positive : 0<p)
    (clock : ∀ t, T≤t → zrow L (t+p) 1=zrow L t 1) :
    ∃ i j, 0<i ∧ i<j ∧ j≤3^(T+p)+1 ∧ ∀ k t, zrow L t (i+k)=zrow L t (j+k) := by
  obtain ⟨i,j,lo,lt,hi,same⟩ := spatial_tail (a:=fun t => zrow L t 1) positive clock
  refine ⟨i,j,lo,lt,hi,fun k t => ?_⟩
  rw [history_eq_recon L (i+k),history_eq_recon L (j+k)]
  exact same k t

#print axioms temporal
#print axioms spatial_tail
#print axioms wall_clock_carpet
end W51.SponsorTemporalSpatialPeriod
