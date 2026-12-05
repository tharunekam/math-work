import W51PhaseWindow
import W51StrobedStrip

namespace W51.PhaseWindow

open W51.GateLanguage W51.StrobedStrip W51.RecurringFork

/-- The first d cells strictly east of the center at the specified time. -/
def window (s : Nat → Int → Bool) (t d : Nat) : Nat :=
  pack (fun i => s t ((i+1 : Nat) : Int)) d

private def agreement (s : Nat → Int → Bool) (t u d : Nat) : Prop :=
  ∀ i, i<d → s t ((i+1 : Nat) : Int)=s u ((i+1 : Nat) : Int)

private theorem read_window (s : Nat → Int → Bool) (t u d : Nat) :
    window s t d=window s u d ↔ agreement s t u d := pack_ext _ _ _

private theorem shrink (s : Nat → Int → Bool) (update : W51.Word13.Evolves s)
    (t u d : Nat) (boundary : s t 0=s u 0) (old : agreement s t u (d+1)) :
    agreement s (t+1) (u+1) d := by
  intro i hi
  have left : s t (((i+1 : Nat) : Int)-1)=s u (((i+1 : Nat) : Int)-1) := by
    cases i with
    | zero => exact boundary
    | succ i =>
      simpa only [show (((i+1+1 : Nat) : Int)-1)=((i+1 : Nat) : Int) by omega] using old i (by omega)
  have mid := old i (by omega)
  have right := old (i+1) (by omega)
  rw [update t,update u,left,mid,show (((i+1 : Nat) : Int)+1)=((i+1+1 : Nat) : Int) by omega,right]

private theorem cone (s : Nat → Int → Bool) (update : W51.Word13.Evolves s) (t u : Nat)
    (clock : ∀ i, s (t+i) 0=s (u+i) 0) (k d : Nat)
    (old : agreement s t u (d+k)) : agreement s (t+k) (u+k) d := by
  induction k generalizing d with
  | zero => exact old
  | succ k ih =>
    have wide : agreement s t u ((d+1)+k) := by simpa only [show d+1+k=d+(k+1) by omega] using old
    exact shrink s update (t+k) (u+k) d (clock k) (ih (d+1) wide)

private theorem center_shift (s : Nat → Int → Bool) (N p : Nat) (clock : Repeats (fun t => s t 0) N p)
    (t : Nat) (late : N≤t) (j : Nat) : s (t+p*j) 0=s t 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have h : s (t+p*j+p) 0=s (t+p*j) 0 := clock (t+p*j) (by omega)
    exact h.trans ih

/-- At every prescribed center-clock phase, a fixed eastern prefix of any
width d occurs arbitrarily late with two distinct extensions to width d+p.
Both extensions are observed in the actual singleton orbit. -/
theorem each_phase (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (N p : Nat) (hp : 0<p)
    (clock : Repeats (fun t => s t 0) N p) (r d : Nat) (hr : r<p) :
    ∃ v a b, v<2^d ∧ a<2^(d+p) ∧ b<2^(d+p) ∧ a≠b ∧ ∀ T, ∃ t u, T≤t ∧ T≤u ∧
      window s (N+(r+p*t)) d=v ∧ window s (N+(r+p*u)) d=v ∧
      window s (N+(r+p*t)) (d+p)=a ∧ window s (N+(r+p*u)) (d+p)=b := by
  let time (t : Nat) := N+(r+p*t)
  let small (t : Nat) := window s (time t) d
  let large (t : Nat) := window s (time t) (d+p)
  have same (t u i : Nat) : s (time t+i) 0=s (time u+i) 0 := by
    have atPhase (j : Nat) : s (time j+i) 0=s (N+r+i) 0 := by
      rw [show time j+i=(N+r+i)+p*j by dsimp [time]; omega]
      exact center_shift s N p clock _ (by omega) j
    exact (atPhase t).trans (atPhase u).symm
  have next (t u : Nat) (e : large t=large u) : small (t+1)=small (u+1) := by
    have h := cone s update (time t) (time u) (same t u) p d ((read_window _ _ _ _).mp e)
    have tick (j : Nat) : time (j+1)=time j+p := by dsimp [time]; rw [Nat.mul_succ]; omega
    exact (read_window _ _ _ _).mpr (by simpa only [tick] using h)
  obtain ⟨r',hr',_,non⟩ := aperiodic_white_phase s start update N p hp clock
  let k := if r≤r' then r'-r else p+r'-r
  let b := if r≤r' then 0 else 1
  have short : k<p := by dsimp [k]; split <;> omega
  have shift : r+k=r'+p*b := by
    dsimp [k,b]; split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega
  have atClock (j : Nat) : time j+k=N+(r'+p*(j+b)) := by
    dsimp [time]; rw [Nat.mul_add]; omega
  have ap (T q : Nat) (pos : 0<q) : ∃ t, T≤t ∧ large (t+q)≠large t := by
    apply Classical.byContradiction
    intro no
    apply non
    refine ⟨T+b,q,pos,fun t ht => ?_⟩
    let j := t-b
    have rel : j+b=t := by dsimp [j]; omega
    have equal : large (j+q)=large j := Classical.byContradiction (fun h => no ⟨j,by omega,h⟩)
    have old := (read_window _ _ _ _).mp equal
    have narrow : agreement s (time (j+q)) (time j) (1+k) :=
      fun i h => old i (by omega)
    have h := cone s update _ _ (same (j+q) j) k 1 narrow 0 (by decide)
    rw [atClock,atClock,show j+q+b=t+q by omega,rel] at h
    exact h
  exact repeated_extensions _ _ small large (fun _ => pack_bound _ _) (fun _ => pack_bound _ _) next ap

#print axioms window
#print axioms each_phase
end W51.PhaseWindow
