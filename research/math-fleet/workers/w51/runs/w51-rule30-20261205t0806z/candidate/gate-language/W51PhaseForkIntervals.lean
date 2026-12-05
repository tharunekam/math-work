import W51PhasePhysical

/-! A least disagreement between two recurrent extensions locates a real
one-cell spatial fork of a prescribed clock phase in every p columns. -/

namespace W51.PhaseForkIntervals
open W51.PhaseWindow W51.GateLanguage W51.RecurringFork

/-- At phase r, either color actually extends the same d-cell prefix
arbitrarily late along the singleton orbit. -/
def Branch (s : Nat → Int → Bool) (N p r d : Nat) : Prop :=
  ∃ v, ∀ z : Bool, ∀ T, ∃ t, T≤t ∧ window s (N+(r+p*t)) d=v ∧ s (N+(r+p*t)) ((d+1 : Nat) : Int)=z

private theorem least_bad (P : Nat → Prop) (i : Nat) (w : P i) :
    ∃ j, j≤i ∧ P j ∧ ∀ a, a<j → ¬ P a := by
  induction i using Nat.strongRecOn
  rename_i i ih
  by_cases old : ∃ a, a<i ∧ P a
  · obtain ⟨a,ha,h⟩ := old
    obtain ⟨j,jl,b,least⟩ := ih a ha h
    exact ⟨j,by omega,b,least⟩
  · exact ⟨i,by omega,w,fun a ha h => old ⟨a,ha,h⟩⟩

private theorem other_color (a b z : Bool) (ab : a≠b) (az : a≠z) : b=z := by
  cases a <;> cases b <;> cases z <;> simp_all

/-- Every interval of p consecutive eastern prefix depths contains a
genuine recurrent single-cell fork for each prescribed clock phase. -/
theorem every_interval (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : W51.Word13.Evolves s) (N p : Nat) (hp : 0<p) (center : Repeats (fun t => s t 0) N p)
    (r d : Nat) (hr : r<p) : ∃ n, d≤n ∧ n<d+p ∧ Branch s N p r n := by
  let time (i : Nat) := N+(r+p*i)
  let x (t i : Nat) := s (time t) ((i+1 : Nat) : Int)
  obtain ⟨v,a,b,_,_,_,distinct,forks⟩ := each_phase s start update N p hp center r d hr
  obtain ⟨t,u,_,_,lt,lu,at_,au⟩ := forks 0
  have different : ∃ i, i<d+p ∧ x t i≠x u i := by
    apply Classical.byContradiction
    intro none
    have e : window s (time t) (d+p)=window s (time u) (d+p) :=
      (pack_ext _ _ _).mpr (fun i hi => Classical.byContradiction (fun bad => none ⟨i,hi,bad⟩))
    exact distinct (at_.symm.trans (e.trans au))
  obtain ⟨i,lim,di⟩ := different
  obtain ⟨n,ni,ne,minimal⟩ := least_bad (fun j => x t j≠x u j) i di
  have low : d≤n := by
    by_cases early : n<d
    · exact False.elim (ne ((pack_ext _ _ _).mp (lt.trans lu.symm) n early))
    · omega
  have before (j : Nat) (hj : j<n) : x t j=x u j := Classical.byContradiction (minimal j hj)
  have wide : n<d+p := by omega
  refine ⟨n,low,wide,window s (time t) n,?_⟩
  intro z T
  obtain ⟨m,k,mt,kt,_,_,ma,kb⟩ := forks T
  have left (j : Nat) (hj : j<d+p) : x m j=x t j := (pack_ext _ _ _).mp (ma.trans at_.symm) j hj
  have right (j : Nat) (hj : j<d+p) : x k j=x u j := (pack_ext _ _ _).mp (kb.trans au.symm) j hj
  by_cases first : x t n=z
  · refine ⟨m,mt,(pack_ext _ _ _).mpr (fun j hj => left j (by omega)),(left n wide).trans first⟩
  · have second := other_color _ _ _ ne first
    refine ⟨k,kt,(pack_ext _ _ _).mpr ?_,(right n wide).trans second⟩
    intro j hj
    exact (right j (by omega)).trans (before j hj).symm

#print axioms Branch
#print axioms every_interval
end W51.PhaseForkIntervals
