import W51RecurringFork

namespace W51.PhaseWindow

open W51.RecurringFork

private theorem choose_late (n : Nat) (x : Nat → Nat) (bounded : ∀ t, x t<n)
    (P : Nat → Prop) (often : ∀ T, ∃ t, T≤t ∧ P t) :
    ∃ v, v<n ∧ ∀ T, ∃ t, T≤t ∧ P t ∧ x t=v := by
  apply finite_choice n (fun T v => ∃ t, T≤t ∧ P t ∧ x t=v)
  · rintro t u i le ⟨j,h,b,e⟩
    exact ⟨j,by omega,b,e⟩
  · intro T
    obtain ⟨t,h,b⟩ := often T
    exact ⟨x t,bounded t,t,h,b,rfl⟩

/-- In a finite observation of a nonperiodic sequence of larger windows,
if the large window determines the next small observation, then two fixed
large windows extend the same small observation arbitrarily late. -/
theorem repeated_extensions (n m : Nat) (small large : Nat → Nat)
    (lo : ∀ t, small t<n) (hi : ∀ t, large t<m)
    (step_ : ∀ t u, large t=large u → small (t+1)=small (u+1))
    (ap : ∀ T q, 0<q → ∃ t, T≤t ∧ large (t+q)≠large t) :
    ∃ v a b, v<n ∧ a<m ∧ b<m ∧ a≠b ∧ ∀ T, ∃ t u, T≤t ∧ T≤u ∧
      small t=v ∧ small u=v ∧ large t=a ∧ large u=b := by
  have forkAt (T : Nat) : ∃ t u, T≤t ∧ T≤u ∧ small t=small u ∧ large t≠large u := by
    apply Classical.byContradiction
    intro none
    have determines (t u : Nat) (ht : T≤t) (hu : T≤u) (h : small t=small u) :
        large t=large u := Classical.byContradiction (fun bad => none ⟨t,u,ht,hu,h,bad⟩)
    obtain ⟨v,_,seen⟩ := choose_late n small lo (fun _ => True) (fun k => ⟨k,by omega,True.intro⟩)
    obtain ⟨i,late,_,first⟩ := seen T
    obtain ⟨j,later,_,second⟩ := seen (i+1)
    let q := j-i
    have pos : 0<q := by dsimp [q]; omega
    have offset : i+q=j := by dsimp [q]; omega
    have synchronized (k : Nat) : small (i+k)=small (j+k) := by
      induction k with
      | zero => simpa using first.trans second.symm
      | succ k ih => exact step_ (i+k) (j+k) (determines _ _ (by omega) (by omega) ih)
    obtain ⟨t,ht,different⟩ := ap i q pos
    have s := synchronized (t-i)
    rw [show i+(t-i)=t by omega,show j+(t-i)=t+q by omega] at s
    exact different (determines _ _ (by omega) (by omega) s.symm)
  let F (T v : Nat) := ∃ t u, T≤t ∧ T≤u ∧ small t=v ∧ small u=v ∧ large t≠large u
  have dF (t u v : Nat) (h : t≤u) : F u v → F t v := by
    rintro ⟨i,j,hi,hj,a,b,d⟩
    exact ⟨i,j,by omega,by omega,a,b,d⟩
  have atF (T : Nat) : ∃ v, v<n ∧ F T v := by
    obtain ⟨t,u,ht,hu,e,d⟩ := forkAt T
    exact ⟨small t,lo t,t,u,ht,hu,rfl,e.symm,d⟩
  obtain ⟨v,hv,stable⟩ := finite_choice n F dF atF
  let L (T a : Nat) := ∃ t u, T≤t ∧ T≤u ∧ small t=v ∧ small u=v ∧ large t=a ∧ large t≠large u
  have dL (t u a : Nat) (h : t≤u) : L u a → L t a := by
    rintro ⟨i,j,hi,hj,l,r,eq,d⟩
    exact ⟨i,j,by omega,by omega,l,r,eq,d⟩
  have atL (T : Nat) : ∃ a, a<m ∧ L T a := by
    obtain ⟨t,u,ht,hu,l,r,d⟩ := stable T
    exact ⟨large t,hi t,t,u,ht,hu,l,r,rfl,d⟩
  obtain ⟨a,ha,stableL⟩ := finite_choice m L dL atL
  let R (T b : Nat) := ∃ t u, T≤t ∧ T≤u ∧ small t=v ∧ small u=v ∧ large t=a ∧ large u=b ∧ large t≠large u
  have dR (t u b : Nat) (h : t≤u) : R u b → R t b := by
    rintro ⟨i,j,hi,hj,l,r,e,f,d⟩
    exact ⟨i,j,by omega,by omega,l,r,e,f,d⟩
  have atR (T : Nat) : ∃ b, b<m ∧ R T b := by
    obtain ⟨t,u,ht,hu,l,r,e,d⟩ := stableL T
    exact ⟨large u,hi u,t,u,ht,hu,l,r,e,rfl,d⟩
  obtain ⟨b,hb,stableR⟩ := finite_choice m R dR atR
  obtain ⟨i,j,_,_,_,_,l,r,d⟩ := stableR 0
  refine ⟨v,a,b,hv,ha,hb,(fun eq => d (l.trans (eq.trans r.symm))),fun T => ?_⟩
  obtain ⟨t,u,ht,hu,l,r,e,f,_⟩ := stableR T
  exact ⟨t,u,ht,hu,l,r,e,f⟩

#print axioms repeated_extensions
end W51.PhaseWindow
