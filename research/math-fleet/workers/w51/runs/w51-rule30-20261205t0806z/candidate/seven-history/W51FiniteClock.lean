import W51StrongClock
import W51RecurringFork

/-! Eventual confinement to the infinitely recurring vertices transfers
the linear bound from a strongly connected component to an arbitrary
finite graph. States absent from the recurrent tail can be represented
by a recurring reference vertex, preserving the original n-state bound. -/
namespace W51.FiniteClock
open W51.FiniteGateGraph

def Recurs (x : Nat → Nat) (v : Nat) := ∀ T, ∃ t, T≤t ∧ x t=v

theorem stable_vertices (n : Nat) (x : Nat → Nat) (bound : ∀ t, x t<n) :
    ∃ T, ∀ t, T≤t → Recurs x (x t) := by
  classical
  apply Classical.byContradiction
  intro missing
  have atTime (T : Nat) : ∃ v, v<n ∧ ¬Recurs x v ∧ ∃ t, T≤t ∧ x t=v := by
    apply Classical.byContradiction
    intro no
    apply missing
    refine ⟨T,?_⟩
    intro t late
    exact Classical.byContradiction (fun bad => no ⟨x t,bound t,bad,t,late,rfl⟩)
  obtain ⟨v,_,always⟩ := W51.RecurringFork.finite_choice n
    (fun T v => ¬Recurs x v ∧ ∃ t, T≤t ∧ x t=v)
    (fun _ _ _ le witness => by
      obtain ⟨absent,t,ht,eq⟩ := witness
      exact ⟨absent,t,by omega,eq⟩) atTime
  exact (always 0).1 (fun T => (always T).2)

/-- In every bounded presentation of an infinite Boolean observation,
either its tail clock has period at most n, or every bit sequence
appears in the original finite graph with stride strictly below 6n. -/
theorem linear_dichotomy (n : Nat) (E : Nat → Nat → Prop) (read : Nat → Bool)
    (x : Nat → Nat) (bound : ∀ t, x t<n) (actual : ∀ t, E (x t) (x (t+1))) :
    (∃ T p, 0<p ∧ p≤n ∧ ∀ t, T≤t → read (x (t+p))=read (x t)) ∨
    ∃ v L k, L<6*n ∧ k<2*n ∧ k<L ∧ ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
      y 0=v ∧ (∀ t, y t<n ∧ E (y t) (y (t+1))) ∧ ∀ j, read (y (j*L+k))=bits j := by
  classical
  obtain ⟨T,tail⟩ := stable_vertices n x bound
  let proj (v : Nat) := if Recurs x v then v else x T
  have keeps (t : Nat) (late : T≤t) : proj (x t)=x t := if_pos (tail t late)
  have image (v : Nat) : Recurs x (proj v) := by
    unfold proj
    split
    · assumption
    · exact tail T (Nat.le_refl _)
  have small (v : Nat) : proj v<n := by
    obtain ⟨u,_,hit⟩ := image v 0
    rw [←hit]
    exact bound u
  let F (a b : Nat) := E (proj a) (proj b)
  have connected (a b : Nat) (ha : a<n) (hb : b<n) :
      ∃ l, ∃ w : Walk F a b l, ∀ i, i≤l → w.vertex i<n := by
    obtain ⟨u,hu,first⟩ := image a T
    obtain ⟨w,hw,last⟩ := image b (u+1)
    let l := w-u
    have pos : 0<l := by dsimp only [l]; omega
    have finish : u+l=w := by dsimp only [l]; omega
    let loc (i : Nat) := if i=0 then a else if i=l then b else x (u+i)
    have identifies (i : Nat) : proj (loc i)=x (u+i) := by
      by_cases zero : i=0
      · subst i
        simpa only [loc,if_true,Nat.add_zero] using first.symm
      · by_cases endAt : i=l
        · subst i
          simpa only [loc,if_neg zero,if_true,finish] using last.symm
        · simp only [loc,if_neg zero,if_neg endAt]
          exact keeps _ (by omega)
    let path : Walk F a b l := {
      vertex := loc
      first := by simp only [loc,if_true]
      last := by simp only [loc,if_neg (show ¬ l=0 by omega),if_true]
      step := fun i _ => by
        change E (proj (loc i)) (proj (loc (i+1)))
        rw [identifies,identifies]
        exact actual (u+i) }
    refine ⟨l,path,?_⟩
    intro i _
    change loc i<n
    unfold loc
    split
    · exact ha
    · split
      · exact hb
      · exact bound _
  let after (t : Nat) := x (T+t)
  have moves (t : Nat) : F (after t) (after (t+1)) := by
    change E (proj (x (T+t))) (proj (x (T+(t+1))))
    rw [keeps _ (by omega),keeps _ (by omega)]
    exact actual (T+t)
  have result := W51.StrongClock.bounded_linear_dichotomy n F (fun v => read (proj v))
    connected after (fun t => bound (T+t)) moves
  rcases result with ⟨p,hp,hn,per⟩ | ⟨v,L,k,hL,hk,inside,signals⟩
  · left
    refine ⟨T+(n-1),p,hp,hn,?_⟩
    intro t late
    have translated := per (t-T) (by omega)
    change read (proj (x (T+(t-T+p))))=read (proj (x (T+(t-T)))) at translated
    rw [keeps _ (by omega),keeps _ (by omega),show T+(t-T+p)=t+p by omega,
      show T+(t-T)=t by omega] at translated
    exact translated
  · right
    refine ⟨proj v,L,k,hL,hk,inside,?_⟩
    intro bits
    obtain ⟨y,initial,valid,obs⟩ := signals bits
    exact ⟨fun t => proj (y t),congrArg proj initial,fun t => ⟨small _,(valid t).2⟩,obs⟩

/-- Under the singleton center periodicity hypothesis, the effective gate
is aperiodic. Every bounded graph presentation of any tail of that gate
therefore realizes all binary signals with linear stride. -/
theorem physical_linear_samples (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (center : W51.GateLanguage.EventuallyPeriodic (fun t => s t 0))
    (N n : Nat) (E : Nat → Nat → Prop) (read : Nat → Bool) (x : Nat → Nat)
    (bound : ∀ t, x t<n) (actual : ∀ t, E (x t) (x (t+1)))
    (observation : ∀ t, read (x t)=(s (N+t) 0 || s (N+t) 1)) :
    ∃ v L k, L<6*n ∧ k<2*n ∧ k<L ∧ ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
      y 0=v ∧ (∀ t, y t<n ∧ E (y t) (y (t+1))) ∧ ∀ j, read (y (j*L+k))=bits j := by
  rcases linear_dichotomy n E read x bound actual with ⟨T,p,hp,_,per⟩ | signals
  · exfalso
    apply W51.GateLanguage.physical_gate_aperiodic s start update center
    refine ⟨N+T,p,hp,?_⟩
    intro t late
    have before : N+(t-N)=t := by omega
    have after : N+(t-N+p)=t+p := by omega
    calc
      _ = read (x (t-N+p)) := by rw [observation,after]
      _ = read (x (t-N)) := per _ (by omega)
      _ = _ := by rw [observation,before]
  · exact signals

#print axioms physical_linear_samples

#print axioms stable_vertices
#print axioms linear_dichotomy
end W51.FiniteClock
