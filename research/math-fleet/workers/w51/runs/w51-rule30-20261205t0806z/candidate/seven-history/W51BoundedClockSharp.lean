import W51BoundedClock

/-! A deterministic n-cycle whose observation is black at one vertex
has least eventual period exactly n. Hence the n in the first alternative
of the bounded-clock theorem is optimal. -/
namespace W51.BoundedClockSharp

theorem deterministic_observation (E : Nat → Nat → Prop) (read : Nat → Bool)
    (det : ∀ a b c, E a b → E a c → b=c) :
    ¬ ∃ v L k, ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
      y 0=v ∧ (∀ t, E (y t) (y (t+1))) ∧ ∀ j, read (y (j*L+k))=bits j := by
  rintro ⟨v,L,k,signals⟩
  obtain ⟨a,a₀,am,ar⟩ := signals (fun _ => false)
  obtain ⟨b,b₀,bm,br⟩ := signals (fun _ => true)
  have same (t : Nat) : a t=b t := by
    induction t with
    | zero => exact a₀.trans b₀.symm
    | succ t ih =>
      have e := am t
      rw [ih] at e
      exact det _ _ _ e (bm t)
  have zero : read (a k)=false := by simpa only [Nat.zero_mul,Nat.zero_add] using ar 0
  have one : read (b k)=true := by simpa only [Nat.zero_mul,Nat.zero_add] using br 0
  rw [same k,one] at zero
  contradiction

def mark (n t : Nat) : Bool := decide (t%n=0)

/-- The full set of eventually admissible clocks for this unary marker
is exactly the set of multiples of the directed cycle length. -/
theorem eventual_period_iff_dvd (n p : Nat) (positive : 0<n) :
    (∃ T, ∀ t, T≤t → mark n (t+p)=mark n t) ↔ n∣p := by
  constructor
  · rintro ⟨T,clock⟩
    let t := n*(T+1)
    have late : T≤t := by
      have le := Nat.le_mul_of_pos_left (T+1) positive
      dsimp only [t]
      omega
    have first : mark n t=true := by simp [mark,t]
    have on := (clock t late).trans first
    have residue : (t+p)%n=0 := of_decide_eq_true on
    rw [show t+p=n*(T+1)+p from rfl,Nat.mul_add_mod_self_left] at residue
    exact Nat.dvd_of_mod_eq_zero residue
  · rintro ⟨k,rfl⟩
    refine ⟨0,fun t _ => ?_⟩
    unfold mark
    rw [Nat.add_comm t,Nat.mul_add_mod_self_left]

theorem cycle_clock (n : Nat) (positive : 0<n) :
    (∀ t, t%n<n) ∧ (∀ t, ((t%n)+1)%n=(t+1)%n) ∧
    (∀ t, mark n (t+n)=mark n t) ∧
    ∀ T p, 0<p → p<n → ∃ t, T≤t ∧ mark n (t+p)≠mark n t := by
  refine ⟨fun _ => Nat.mod_lt _ positive,?_,?_,?_⟩
  · intro t
    have decompose := Nat.mod_add_div t n
    have e : t+1=n*(t/n)+(t%n+1) := by omega
    rw [e,Nat.mul_add_mod_self_left]
  · intro t
    simp only [mark,Nat.add_mod_right]
  · intro T p hp short
    classical
    apply Classical.byContradiction
    intro no
    have clock (t : Nat) (late : T≤t) : mark n (t+p)=mark n t :=
      Classical.byContradiction (fun bad => no ⟨t,late,bad⟩)
    have divides := (eventual_period_iff_dvd n p positive).mp ⟨T,clock⟩
    exact (Nat.not_le_of_lt short) (Nat.le_of_dvd hp divides)

#print axioms eventual_period_iff_dvd

#print axioms deterministic_observation
#print axioms cycle_clock
end W51.BoundedClockSharp
