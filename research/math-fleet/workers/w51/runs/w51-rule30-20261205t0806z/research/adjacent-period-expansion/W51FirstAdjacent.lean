import W51AllIsolatedPhases

namespace W51.FirstAdjacent
open W51.ForcedHalf (step simulate)
open W51.AllIsolatedPhases (off Hits)

def double (p r t : Nat) := decide (t%p=r ∨ t%p=(r+1)%p)

private theorem goodBit {w u : Nat → Bool} {h : Nat} (live : ¬Hits w u h)
    (t : Nat) (inside : t<h) (on : w t=true) :
    simulate w u t 0=(!w (t+1)) := by
  have ne : simulate w u t 0≠w (t+1) := fun e => live ⟨t,inside,on,e⟩
  cases a : simulate w u t 0 <;> cases b : w (t+1) <;> simp_all

private theorem same_until {w u : Nat → Bool} {a h : Nat} (enough : a≤h)
    (before : ∀ t,t<a → w t=true → w (t+1)=false) (safe : ¬Hits w u h) :
    ∀ t,t≤a → simulate w u t=simulate off u t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have prior := ih (by omega)
    change step (w t) (simulate w u t)=step false (simulate off u t)
    cases on : w t with
    | false => rw [prior]
    | true =>
      have val : simulate w u t 0=true := by
        simpa only [before t (by omega) on,Bool.not_false] using goodBit safe t (by omega) on
      rw [←prior]
      funext j
      cases j with
      | zero => simp [step,val]
      | succ j => rfl

/-- At the first run of exactly two black cells, any row still obeying
the adjacent-driver law has two white observations in the autonomous
experiment at the same ages. Earlier isolated inputs may be present. -/
theorem white_pair (w u : Nat → Bool) (a h : Nat) (room : a+1<h)
    (prior : ∀ t,t<a → w t=true → w (t+1)=false)
    (first : w a=true) (second : w (a+1)=true) (after : w (a+2)=false)
    (safe : ¬Hits w u h) :
    simulate off u a 0=false ∧ simulate off u (a+1) 0=false := by
  have same := same_until (by omega : a≤h) prior safe a (Nat.le_refl _)
  have atA : simulate w u a 0=false := by
    simpa only [second,Bool.not_true] using goodBit safe a (by omega) first
  have atB : simulate w u (a+1) 0=true := by
    simpa only [after,Bool.not_false] using goodBit safe (a+1) room second
  refine ⟨(congrFun same 0).symm.trans atA,?_⟩
  change xor (simulate w u a 1) (simulate w u a 0 || w a)=true at atB
  change xor (simulate off u a 1) (simulate off u a 0 || false)=false
  rw [←same,atA]
  rw [atA,first] at atB
  cases s : simulate w u a 1 <;> simp_all

theorem neighbor_ne (p r : Nat) (hp : 2≤p) (hr : r<p) : (r+1)%p≠r := by
  by_cases short : r+1<p
  · rw [Nat.mod_eq_of_lt short]; omega
  · rw [show r+1=p by omega,Nat.mod_self]; omega

private theorem pattern (p r : Nat) (hp : 3≤p) (hr : r<p) :
    (∀ t,t<r → double p r t=true → double p r (t+1)=false) ∧
    double p r r=true ∧ double p r (r+1)=true ∧ double p r (r+2)=false := by
  have on : double p r r=true := decide_eq_true (Or.inl (Nat.mod_eq_of_lt hr))
  have next : double p r (r+1)=true := decide_eq_true (Or.inr rfl)
  by_cases short : r+1<p
  · have nextMod := Nat.mod_eq_of_lt short
    refine ⟨?_,on,next,?_⟩
    · intro t ht yes
      have both := of_decide_eq_true yes
      change t%p=r ∨ t%p=(r+1)%p at both
      rw [Nat.mod_eq_of_lt (by omega : t<p),nextMod] at both
      omega
    · apply decide_eq_false
      change ¬((r+2)%p=r ∨ (r+2)%p=(r+1)%p)
      rw [nextMod]
      by_cases earlier : r+2<p
      · rw [Nat.mod_eq_of_lt earlier]; omega
      · rw [show r+2=p by omega,Nat.mod_self]; omega
  · have zero : (r+1)%p=0 := by rw [show r+1=p by omega,Nat.mod_self]
    refine ⟨?_,on,next,?_⟩
    · intro t ht yes
      have both := of_decide_eq_true yes
      change t%p=r ∨ t%p=(r+1)%p at both
      rw [Nat.mod_eq_of_lt (by omega : t<p),zero] at both
      have t0 : t=0 := by omega
      subst t
      apply decide_eq_false
      change ¬(1%p=r ∨ 1%p=(r+1)%p)
      rw [Nat.mod_eq_of_lt (by omega : 1<p),zero]
      omega
    · apply decide_eq_false
      change ¬((r+2)%p=r ∨ (r+2)%p=(r+1)%p)
      rw [show r+2=1+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<p),zero]
      omega

theorem rotated_white_pair (p r h : Nat) (u : Nat → Bool) (hp : 3≤p) (hr : r<p) (room : r+1<h)
    (safe : ¬Hits (double p r) u h) :
    simulate off u r 0=false ∧ simulate off u (r+1) 0=false := by
  obtain ⟨prior,first,second,after⟩ := pattern p r hp hr
  exact white_pair _ u _ h room prior first second after safe

#print axioms white_pair
#print axioms rotated_white_pair
end W51.FirstAdjacent
