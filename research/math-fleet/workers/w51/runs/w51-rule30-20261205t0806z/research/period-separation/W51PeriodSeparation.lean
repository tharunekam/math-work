import W51InfiniteObservations
import W51AllIsolatedPhases

namespace W51.PeriodSeparation
open W51.InfiniteObservations (initial measured)
open W51.ForcedHalf (simulate step)
open W51.AllIsolatedPhases (off Isolated Hits hits_iff)

def pair (p t : Nat) := decide (t%p<2)

def Legal (w u : Nat → Bool) :=
  ∀ t,w t=true → simulate w u t 0≠w (t+1)

/-- Three sample times of an arithmetic progression cannot all remain
in residues zero and one unless its stride is divisible by p, for p≥3. -/
theorem three_samples (p q a : Nat) (hp : 3≤p) (different : q%p≠0) :
    2≤a%p ∨ 2≤(a+q)%p ∨ 2≤(a+q+q)%p := by
  have hd := Nat.mod_lt q (show 0<p by omega)
  have move (t : Nat) : (t+q)%p=(t%p+q%p)%p := Nat.add_mod t q p
  apply Classical.byContradiction
  intro missing
  have first : a%p≤1 := by omega
  have second : (a+q)%p≤1 := by omega
  have third : (a+q+q)%p≤1 := by omega
  by_cases zero : a%p=0
  · have val : (a+q)%p=q%p := by rw [move,zero,Nat.zero_add,Nat.mod_eq_of_lt hd]
    have one : q%p=1 := by omega
    have last : (a+q+q)%p=2 := by rw [move,val,one,Nat.mod_eq_of_lt (by omega : 1+1<p)]
    omega
  · have one : a%p=1 := by omega
    by_cases small : 1+q%p<p
    · have val : (a+q)%p=1+q%p := by rw [move,one,Nat.mod_eq_of_lt small]
      omega
    · have endpt : 1+q%p=p := by omega
      have val : (a+q)%p=0 := by rw [move,one,endpt,Nat.mod_self]
      have last : (a+q+q)%p=q%p := by rw [move,val,Nat.zero_add,Nat.mod_eq_of_lt hd]
      omega

private theorem normal (w : Nat → Bool) (p : Nat) (per : ∀ t,w (t+p)=w t) (t : Nat) :
    w t=w (t%p) := by
  have many (k : Nat) : w (t%p+p*k)=w (t%p) := by
    induction k with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,per,ih]
  simpa only [Nat.mod_add_div] using many (t/p)

private theorem bit (w u : Nat → Bool) (legal : Legal w u) (t : Nat) (on : w t=true) :
    simulate w u t 0=(!w (t+1)) := by
  have different := legal t on
  cases h : simulate w u t 0 <;> cases e : w (t+1) <;> simp_all

private def selection (p t : Nat) := if pair p t then pair p else off
private def desired (p t : Nat) := if pair p t then !(pair p (t+1)) else false
def row (p : Nat) := initial (selection p) (desired p)

/-- A fixed adjacent-black periodic driver survives for all time on this
initial row. Its autonomous boundary is white throughout the first p ticks
and at every later time outside residues zero and one. -/
theorem row_laws (p : Nat) (hp : 3≤p) :
    Legal (pair p) (row p) ∧ (∀ t,t<p → simulate off (row p) t 0=false) ∧
      ∀ t,2≤t%p → simulate off (row p) t 0=false := by
  let u := row p
  have readings (t : Nat) : W51.InfiniteObservations.read (selection p) u t=desired p t :=
    measured (selection p) (desired p) t
  have wlaw : Legal (pair p) u := by
    intro t on
    have val : simulate (pair p) u t 0=(!pair p (t+1)) := by
      simpa only [W51.InfiniteObservations.read,selection,desired,on,if_true] using readings t
    rw [val]
    cases pair p (t+1) <;> decide
  have outside (t : Nat) (far : 2≤t%p) : simulate off u t 0=false := by
    have white : pair p t=false := decide_eq_false (show ¬t%p<2 by omega)
    simpa only [W51.InfiniteObservations.read,selection,desired,white,Bool.false_eq_true,if_false] using readings t
  have z : pair p 0=true := by simp [pair]
  have o : pair p 1=true := by simp [pair,Nat.mod_eq_of_lt (show 1<p by omega)]
  have two : pair p 2=false := by simp [pair,Nat.mod_eq_of_lt (show 2<p by omega)]
  have u0 : u 0=false := by simpa only [simulate,o,Bool.not_true] using bit _ _ wlaw 0 z
  have driven : simulate (pair p) u 1 0=true := by simpa only [two,Bool.not_false] using bit _ _ wlaw 1 o
  have off1 : simulate off u 1 0=false := by
    change xor (u 1) (u 0 || false)=false
    change xor (u 1) (u 0 || pair p 0)=true at driven
    rw [u0,z] at driven
    rw [u0]
    cases h : u 1 <;> simp_all
  refine ⟨wlaw,?_,outside⟩
  intro t ht
  rcases (show t=0 ∨ t=1 ∨ 2≤t by omega) with e | e | high
  · subst t
    exact u0
  · subst t
    exact off1
  · exact outside t (by rwa [Nat.mod_eq_of_lt ht])

/-- The same row accepts an isolated-word witness before q ticks for
q≤p, and before 3q ticks for every q not divisible by p. The adjacent
period-p forcing nevertheless obeys the black-time law forever. -/
theorem isolated_separation (p : Nat) (hp : 3≤p) :
    ∃ u : Nat → Bool, Legal (pair p) u ∧
      ∀ (q : Nat) (w : Nat → Bool), 0<q → (∀ t,w (t+q)=w t) → (∃ t,w t=true) → Isolated w →
        (q≤p → Hits w u q) ∧ (q%p≠0 → Hits w u (3*q)) := by
  let u := row p
  obtain ⟨legal,prefix,sparse⟩ := row_laws p hp
  refine ⟨u,legal,?_⟩
  intro q w hq clock nonempty iso
  obtain ⟨t,black⟩ := nonempty
  let a := t%q
  have ha : a<q := Nat.mod_lt _ hq
  have on : w a=true := (normal w q clock t).symm.trans black
  constructor
  · intro small
    exact (hits_iff _ _ _ iso).mpr ⟨a,ha,on,prefix a (by omega)⟩
  · intro different
    apply (hits_iff _ _ _ iso).mpr
    rcases three_samples p q a hp different with h | h | h
    · exact ⟨a,by omega,on,sparse _ h⟩
    · exact ⟨a+q,by omega,(clock a).trans on,sparse _ h⟩
    · exact ⟨a+q+q,by omega,(clock (a+q)).trans ((clock a).trans on),sparse _ h⟩

private theorem empty (t j : Nat) : simulate off (fun _ => false) t j=false := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    cases j with
    | zero => rw [simulate,step,ih 1,ih 0]; rfl
    | succ j => rw [simulate,step,ih (j+2),ih (j+1),ih j]; rfl

/-- The first p initial sites of the explicit separating row are white. -/
theorem initial_gap (p : Nat) (hp : 3≤p) (j : Nat) (near : j<p) : row p j=false := by
  apply Classical.byContradiction
  intro differs
  obtain ⟨d,le,first⟩ := W51.ForcedHalf.first_of_mismatch (row p) (fun _ => false) j differs
  have seen := (W51.ForcedHalf.first_observation (W51.ForcedHalf.simulate_evolves off (row p))
    (W51.ForcedHalf.simulate_evolves off (fun _ => false)) d 0 first).2
  have white := (row_laws p hp).2.1 d (by omega)
  exact seen (by simpa only [Nat.zero_add] using white.trans (empty d 0).symm)

private def cut (u : Nat → Bool) (n j : Nat) := if j<n then u j else false

private theorem cut_read (u w : Nat → Bool) (n t : Nat) (inside : t<n) :
    simulate w (cut u n) t 0=simulate w u t 0 := by
  apply W51.ForcedPrefixes.prefix_local
    (W51.ForcedHalf.simulate_evolves w (cut u n)) (W51.ForcedHalf.simulate_evolves w u) n
  · intro j hj
    simp only [simulate,cut,if_pos hj]
  · omega

private theorem transfer_hit (u w : Nat → Bool) (h n : Nat) (enough : h≤n)
    (hit : Hits w u h) : Hits w (cut u n) h := by
  obtain ⟨t,ht,on,eq⟩ := hit
  exact ⟨t,ht,on,(cut_read u w n t (by omega)).trans eq⟩

/-- The corresponding finite initial row obeys the adjacent black law
up to any prescribed horizon. All of the isolated-period witnesses in
its causal cone transfer to that same finite row. -/
theorem finite_separation (p h : Nat) (hp : 3≤p) :
    ∃ u : Nat → Bool, (∀ j,max p h≤j → u j=false) ∧ ¬Hits (pair p) u h ∧
      ∀ (q : Nat) (w : Nat → Bool), 0<q → (∀ t,w (t+q)=w t) → (∃ t,w t=true) → Isolated w →
        (q≤p → Hits w u q) ∧ (q%p≠0 → 3*q≤max p h → Hits w u (3*q)) := by
  obtain ⟨u,legal,good⟩ := isolated_separation p hp
  let n := max p h
  refine ⟨cut u n,?_,?_,?_⟩
  · intro j outside
    exact if_neg (Nat.not_lt_of_ge outside)
  · rintro ⟨t,ht,on,hit⟩
    apply legal t on
    exact (cut_read u (pair p) n t (Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _))).symm.trans hit
  · intro q w hq clock nonempty iso
    obtain ⟨small,far⟩ := good q w hq clock nonempty iso
    exact ⟨fun le => transfer_hit u w q n (Nat.le_trans le (Nat.le_max_left _ _)) (small le),
      fun diff inside => transfer_hit u w (3*q) n inside (far diff)⟩

theorem pair_clock (p t : Nat) : pair p (t+p)=pair p t := by
  simp only [pair,Nat.add_mod_right]

theorem pair_adjacent (p : Nat) (hp : 3≤p) : pair p 0=true ∧ pair p 1=true := by
  simp [pair,Nat.mod_eq_of_lt (show 1<p by omega)]

#print axioms initial_gap
#print axioms pair_clock
#print axioms pair_adjacent
#print axioms finite_separation
#print axioms three_samples
#print axioms row_laws
#print axioms isolated_separation
end W51.PeriodSeparation
