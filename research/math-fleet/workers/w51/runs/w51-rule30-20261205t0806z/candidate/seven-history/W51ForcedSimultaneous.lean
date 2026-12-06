import W51ForcedArithmeticLines

/-! Independent Rule 30 drivers may be used for different boundary
readings. The binary digits of a finite seed index can be chosen from
low to high to realize any required observations, even after fixing an
arbitrary arithmetic progression of seeds. -/
namespace W51.ForcedSimultaneous

open W51.ForcedPacked W51.ForcedArithmeticLines

def observation (drivers : Nat → Nat → Bool) (n t : Nat) := cells (drivers t) n t 0

def chooseIndex (drivers : Nat → Nat → Bool) (desired : Nat → Bool)
    (a e m : Nat) : Nat → Nat
  | 0 => 0
  | h+1 =>
    let k := chooseIndex drivers desired a e m h
    if observation drivers (a+(2^e*m)*k) (e+h)=desired (e+h) then k else k+2^h

private theorem select_size (drivers : Nat → Nat → Bool) (desired : Nat → Bool)
    (a e m h : Nat) : chooseIndex drivers desired a e m h<2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    simp only [chooseIndex,Nat.pow_succ]
    split <;> omega

private theorem raised (a e m k h : Nat) :
    a+(2^e*m)*(k+2^h)=2^(e+h)*m+(a+(2^e*m)*k) := by
  rw [Nat.mul_add,Nat.pow_add,Nat.mul_right_comm (2^e) m (2^h)]
  omega

private theorem completes {x y goal : Bool} (flip : x≠y) (miss : x≠goal) : y=goal := by
  cases x <;> cases y <;> cases goal <;> simp_all

/-- One finite seed realizes every specified observation, even when
the full eastern forcing differs between the observation ages. -/
theorem prescribed (drivers : Nat → Nat → Bool) (desired : Nat → Bool)
    (a e m h : Nat) (odd : m%2=1) :
    ∃ k, k<2^h ∧ ∀ i, i<h →
      observation drivers (a+(2^e*m)*k) (e+i)=desired (e+i) := by
  refine ⟨chooseIndex drivers desired a e m h,select_size drivers desired a e m h,?_⟩
  induction h with
  | zero => intro i hi; omega
  | succ h ih =>
    let k := chooseIndex drivers desired a e m h
    let n := a+(2^e*m)*k
    by_cases good : observation drivers n (e+h)=desired (e+h)
    · have indexEq : chooseIndex drivers desired a e m (h+1)=k := if_pos good
      rw [indexEq]
      intro i hi
      by_cases early : i<h
      · exact ih i early
      · have last : i=h := by omega
        subst i; exact good
    · have indexEq : chooseIndex drivers desired a e m (h+1)=k+2^h := if_neg good
      rw [indexEq,raised]
      intro i hi
      have pair := first_on_line (drivers (e+i)) n m (e+h) odd
      by_cases early : i<h
      · exact (pair.1 (e+i) (by omega)).symm.trans (ih i early)
      · have eq : i=h := by omega
        subst i
        exact completes pair.2 good

private theorem repeat_at (w : Nat → Bool) (p : Nat) (clock : ∀ t, w (t+p)=w t)
    (s k : Nat) : w (s+k*p)=w s := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,clock,ih]

private theorem black_in_block (w : Nat → Bool) (p start : Nat) (pos : 0<p)
    (clock : ∀ t, w (t+p)=w t) (black : ∃ t, w t=true) :
    ∃ r, r<p ∧ w (start+r)=true := by
  obtain ⟨t,on⟩ := black
  let b := t%p
  let s := start%p
  have bb : b<p := Nat.mod_lt _ pos
  have ss : s<p := Nat.mod_lt _ pos
  have bt : b+(t/p)*p=t := Nat.mod_add_div' t p
  have st : s+(start/p)*p=start := Nat.mod_add_div' start p
  have hit : w b=true := by
    have back := repeat_at w p clock b (t/p)
    rw [bt] at back
    exact back.symm.trans on
  by_cases order : s≤b
  · refine ⟨b-s,by omega,?_⟩
    rw [show start+(b-s)=b+(start/p)*p by omega,repeat_at w p clock,hit]
  · refine ⟨p-s+b,by omega,?_⟩
    have time : start+(p-s+b)=b+((start/p)+1)*p := by rw [Nat.succ_mul]; omega
    rw [time,repeat_at w p clock,hit]

/-- Any finite collection of nonwhite periodic drivers admits one
common seed on every arithmetic progression. Driver i has its physical
witness in the ith disjoint block of L ages beginning at e. Each
driver may have its own positive period at most L. -/
theorem simultaneous_witnesses (ws : Nat → Nat → Bool) (period : Nat → Nat)
    (a e m N L : Nat) (positive : 0<L) (odd : m%2=1)
    (periods : ∀ i, i<N → 0<period i ∧ period i≤L)
    (clock : ∀ i, i<N → ∀ t, ws i (t+period i)=ws i t)
    (black : ∀ i, i<N → ∃ t, ws i t=true) :
    ∃ k, k<2^(N*L) ∧ ∀ i, i<N → ∃ t, e+i*L≤t ∧ t<e+(i+1)*L ∧
      ws i t=true ∧ cells (ws i) (a+(2^e*m)*k) t 0=ws i (t+1) := by
  let selected (t : Nat) := ws ((t-e)/L)
  let desired (t : Nat) := selected t (t+1)
  obtain ⟨k,bound,trace⟩ := prescribed selected desired a e m (N*L) odd
  refine ⟨k,bound,?_⟩
  intro i inside
  obtain ⟨r,small,on⟩ := black_in_block (ws i) (period i) (e+i*L)
    (periods i inside).1 (clock i inside) (black i inside)
  have fit : r<L := Nat.lt_of_lt_of_le small (periods i inside).2
  have endLe : (i+1)*L≤N*L := Nat.mul_le_mul_right L (by omega)
  have slot : (e+(i*L+r)-e)/L=i := by
    rw [show e+(i*L+r)-e=r+i*L by omega,Nat.add_mul_div_right _ _ positive,
      Nat.div_eq_of_lt fit,Nat.zero_add]
  have posBound : i*L+r<N*L := by rw [Nat.succ_mul] at endLe; omega
  have got := trace (i*L+r) posBound
  change cells (ws ((e+(i*L+r)-e)/L)) _ (e+(i*L+r)) 0=
    ws ((e+(i*L+r)-e)/L) (e+(i*L+r)+1) at got
  rw [slot] at got
  refine ⟨e+(i*L+r),by omega,?_,?_,got⟩
  · rw [Nat.succ_mul]; omega
  · simpa only [Nat.add_assoc] using on

#print axioms prescribed
#print axioms simultaneous_witnesses
end W51.ForcedSimultaneous
