import W51RecurringFork

namespace W51.RecurringFork

open W51.GateLanguage W51.StrobedStrip

def InfEdge (b : Nat → Bool) (a c : Bool) : Prop :=
  ∀ T, ∃ t, T≤t ∧ b t=a ∧ b (t+1)=c

private theorem opposite_return (b : Nat → Bool) (a : Bool) (out : InfEdge b a (!a)) :
    InfEdge b (!a) a := by
  intro T
  apply Classical.byContradiction
  intro missing
  obtain ⟨t,late,_,next⟩ := out T
  have stays (j : Nat) : b (t+1+j)=(!a) := by
    induction j with
    | zero => exact next
    | succ j ih =>
      have cannot : b (t+1+j+1)≠a := fun yes => missing ⟨t+1+j,by omega,ih,yes⟩
      cases h : b (t+1+j+1) <;> cases a <;> simp_all
  obtain ⟨u,hu,back,_⟩ := out (t+1)
  have eq := stays (u-(t+1))
  rw [show t+1+(u-(t+1))=u by omega,back] at eq
  cases a <;> cases eq

/-- At least three pairs recur infinitely in any aperiodic Boolean trace.
For one fixed symbol a they are aa, a(!a) and (!a)a. -/
theorem recurring_pairs (b : Nat → Bool) (non : ¬ EventuallyPeriodic b) :
    ∃ a, InfEdge b a a ∧ InfEdge b a (!a) ∧ InfEdge b (!a) a := by
  obtain ⟨w,_,branch⟩ := recurrent_extensions b non 0
  let a := w%2==1
  have all (c : Bool) : InfEdge b a c := by
    intro T
    obtain ⟨j,late,code,last⟩ := branch T c
    have side := congrArg (fun z : Nat => z%2==1) code
    change (pack (fun i => b (j+i)) 1%2==1)=a at side
    rw [pack,Nat.add_mul_mod_self_left,Nat.add_zero] at side
    have digit (z : Bool) : (((if z then 1 else 0 : Nat)%2)==1)=z := by cases z <;> rfl
    have first : b j=a := (digit (b j)).symm.trans side
    exact ⟨j,late,first,last⟩
  exact ⟨a,all a,all (!a),opposite_return b a (all (!a))⟩

/-- At a single white phase of a proposed center clock, every positive
finite history length admits a fixed history with both following eastern
bits occurring arbitrarily late in the actual singleton. -/
theorem physical_right_special (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (N p : Nat) (hp : 0<p) (center : Repeats (fun t => s t 0) N p) :
    ∃ r, r<p ∧ (∀ j, s (N+(r+p*j)) 0=false) ∧
      ∀ d, ∃ w, w<2^(d+1) ∧ ∀ T (z : Bool), ∃ j, T≤j ∧
        pack (fun i => s (N+(r+p*(j+i))) 1) (d+1)=w ∧ s (N+(r+p*(j+(d+1)))) 1=z := by
  obtain ⟨r,small,white,non⟩ := aperiodic_white_phase s start update N p hp center
  exact ⟨r,small,white,recurrent_extensions _ non⟩

/-- The same physical phase supports every one-sided word without adjacent
copies of (!a) in the graph of pairs actually recurring arbitrarily late.
Here temporal edges are separated by exactly one proposed center period. -/
theorem physical_golden_mean (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (N p : Nat) (hp : 0<p) (center : Repeats (fun t => s t 0) N p) :
    ∃ r a, r<p ∧ (∀ j, s (N+(r+p*j)) 0=false) ∧
      ∀ y : Nat → Bool, (∀ j, y j≠a → y (j+1)=a) →
        ∀ j, InfEdge (fun i => s (N+(r+p*i)) 1) (y j) (y (j+1)) := by
  obtain ⟨r,small,white,non⟩ := aperiodic_white_phase s start update N p hp center
  obtain ⟨a,stay,out,back⟩ := recurring_pairs _ non
  refine ⟨r,a,small,white,fun y rule j => ?_⟩
  by_cases first : y j=a
  · rw [first]
    by_cases last : y (j+1)=a
    · rwa [last]
    · have other : y (j+1)=(!a) := by cases h : y (j+1) <;> cases a <;> simp_all
      rwa [other]
  · have other : y j=(!a) := by cases h : y j <;> cases a <;> simp_all
    rwa [other,rule j first]

#print axioms recurring_pairs
#print axioms physical_right_special
#print axioms physical_golden_mean
end W51.RecurringFork
