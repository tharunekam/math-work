import LeftSpacing

/-! Quantitative propagation of joint periods across a moving Rule 30 prefix. -/
namespace Rule30LeftClocks

def EventuallyPeriodic (f : Nat → Bool) (P : Nat) := ∃T, PeriodicFrom f T P

theorem iter_period {f : Nat → Bool} {T P : Nat} (h : PeriodicFrom f T P)
    (n t : Nat) (ht : T≤t) : f (t+n*P)=f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,h (t+n*P) (by omega),ih]

private theorem shift_far (S P : Nat) (hp : 0<P) : S≤S*P := by
  have h := Nat.mul_le_mul_left S (show 1≤P by omega)
  simpa using h

theorem constant_from_cycle {f : Nat → Bool} {T P S : Nat} (hp : 0<P)
    (h : PeriodicFrom f T P) {v : Bool} (after : ∀t, S≤t → f t=v) :
    ∀t, T≤t → f t=v := by
  intro t ht
  have far := shift_far S P hp
  exact (iter_period h S t ht).symm.trans (after _ (by omega))

theorem halve_from_cycle {f : Nat → Bool} {T P : Nat} (hp : 0<P)
    (h : PeriodicFrom f T (2*P)) (later : EventuallyPeriodic f P) : PeriodicFrom f T P := by
  obtain ⟨S,per⟩ := later
  intro t ht
  have far := shift_far S (2*P) (by omega)
  have a := iter_period h S (t+P) (by omega)
  have b := iter_period h S t ht
  have eq := per (t+S*(2*P)) (by omega)
  rw [show t+S*(2*P)+P=t+P+S*(2*P) by omega,a,b] at eq
  exact eq

theorem block_constant {f : Nat → Bool} {T P : Nat} (hp : 0<P) (h : PeriodicFrom f T P)
    {v : Bool} (block : ∀ t, T≤t → t<T+P → f t=v) (t : Nat) (ht : T≤t) : f t=v := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases near : t<T+P
    · exact block t ht near
    · have e := h (t-P) (by omega)
      rw [show t-P+P=t by omega] at e
      exact e.trans (ih (t-P) (by omega) (by omega))

theorem extend_existing {a b c : Nat → Bool} {T P : Nat} (hp : 0<P) (u : Update a b c)
    (ha : PeriodicFrom a T P) (hb : PeriodicFrom b T P)
    (later : EventuallyPeriodic c P) : PeriodicFrom c (T+P) P := by
  by_cases e : ∃r, T≤r ∧ r<T+P ∧ b r=true
  · obtain ⟨r,hr,hr',on⟩ := e
    intro t ht
    exact reset u ha hb hr on t (by omega)
  · have localOff : ∀t, T≤t → t<T+P → b t=false := by
      intro t lo hi
      cases bval : b t
      · rfl
      · exact False.elim (e ⟨t,lo,hi,bval⟩)
    have zero : ∀t, T≤t → b t=false := fun t ht => block_constant hp hb localOff t ht
    intro t ht
    exact halve_from_cycle hp (toggle u ha zero) later t (by omega)

theorem extend_new {a b c d : Nat → Bool} {T P : Nat}
    (u : Update a b c) (ud : Update b c d)
    (ha : PeriodicFrom a T P) (hb : PeriodicFrom b T P)
    (broken : ¬ EventuallyPeriodic c P) :
    PeriodicFrom c T (2*P) ∧ (∀t, T≤t → b t=false) ∧ ∃S, ∀t, S≤t → d t=true := by
  have jump : ∀S, ¬PeriodicFrom c S P := fun S h => broken ⟨S,h⟩
  have zero : ∀t, T≤t → b t=false := by
    intro t ht
    cases h : b t
    · rfl
    · exact False.elim (jump (t+1) (reset u ha hb ht h))
  obtain ⟨r,hr,pulse⟩ := recurrent_of_new jump true T
  exact ⟨toggle u ha zero,zero,r+1,latch ud zero hr pulse⟩

end Rule30LeftClocks
#print axioms Rule30LeftClocks.iter_period
#print axioms Rule30LeftClocks.constant_from_cycle
#print axioms Rule30LeftClocks.halve_from_cycle
#print axioms Rule30LeftClocks.block_constant
#print axioms Rule30LeftClocks.extend_existing
#print axioms Rule30LeftClocks.extend_new
