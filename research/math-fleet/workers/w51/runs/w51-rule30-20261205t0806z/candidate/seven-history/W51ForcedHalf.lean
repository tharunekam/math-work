import Init

/-! The forced western half is the system in Hee-San's reduction R2,
with index zero immediately west of the prescribed driver. Under a
common driver the first initial discrepancy at index d is visible at
the boundary for the first time after exactly d ticks. For the constant
black driver the stationary comparison row is alternating. This gives
a sharp finite-support deadline for this subcase of H1. -/
namespace W51.ForcedHalf

def Evolves (w : Nat → Bool) (X : Nat → Nat → Bool) : Prop :=
  (∀ t, X (t+1) 0 = xor (X t 1) (X t 0 || w t)) ∧
  (∀ t j, X (t+1) (j+1) = xor (X t (j+2)) (X t (j+1) || X t j))

def First (u v : Nat → Bool) (d : Nat) : Prop :=
  (∀ j, j<d → u j=v j) ∧ u d≠v d

private def gate (w : Nat → Bool) (X : Nat → Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => X t 0 || w t
  | j+1 => X t (j+1) || X t j

private theorem step_at {w X} (e : Evolves w X) (t j : Nat) :
    X (t+1) j=xor (X t (j+1)) (gate w X t j) := by
  cases j with
  | zero => exact e.1 t
  | succ j => exact e.2 t j

private theorem same_gate {w X Y t d} (agree : ∀ j, j<d+1 → X t j=Y t j)
    (j : Nat) (h : j≤d) : gate w X t j=gate w Y t j := by
  cases j with
  | zero => simp only [gate,agree 0 (by omega)]
  | succ j => simp only [gate,agree (j+1) (by omega),agree j (by omega)]

private theorem xor_left_ne {a b c : Bool} (ne : a≠b) : xor a c≠xor b c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem advance {w X Y t d} (ex : Evolves w X) (ey : Evolves w Y)
    (first : First (X t) (Y t) (d+1)) : First (X (t+1)) (Y (t+1)) d := by
  constructor
  · intro j hj
    rw [step_at ex,step_at ey,first.1 (j+1) (by omega),same_gate first.1 j (by omega)]
  · rw [step_at ex,step_at ey,same_gate first.1 d (by omega)]
    exact xor_left_ne first.2

/-- Before the d-th tick the observations agree, and on that tick they differ. -/
theorem first_observation {w X Y} (ex : Evolves w X) (ey : Evolves w Y)
    (d t : Nat) (first : First (X t) (Y t) d) :
    (∀ i, i<d → X (t+i) 0=Y (t+i) 0) ∧ X (t+d) 0≠Y (t+d) 0 := by
  induction d generalizing t with
  | zero => exact ⟨fun _ hi => by omega,first.2⟩
  | succ d ih =>
    obtain ⟨before,last⟩ := ih (t+1) (advance ex ey first)
    constructor
    · intro i hi
      cases i with
      | zero => exact first.1 0 (by omega)
      | succ i => simpa only [show t+(i+1)=t+1+i by omega] using before i (by omega)
    · simpa only [show t+(d+1)=t+1+d by omega] using last

theorem first_of_mismatch (u v : Nat → Bool) (j : Nat) (h : u j≠v j) :
    ∃ d, d≤j ∧ First u v d := by
  classical
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases earlier : ∃ i, i<j ∧ u i≠v i
    · obtain ⟨i,hi,ne⟩ := earlier
      obtain ⟨d,le,first⟩ := ih i hi ne
      exact ⟨d,by omega,first⟩
    · exact ⟨j,Nat.le_refl _,fun i hi => Classical.byContradiction
        (fun ne => earlier ⟨i,hi,ne⟩),h⟩

def alternating : Nat → Bool
  | 0 => false
  | j+1 => !alternating j

def deadline (K : Nat) : Nat := if alternating K then K else K+1

private theorem stationary : Evolves (fun _ => true) (fun _ => alternating) := by
  constructor
  · intro _
    rfl
  · intro _ j
    change (!alternating j) = xor (!(!alternating j)) ((!alternating j) || alternating j)
    cases alternating j <;> rfl

private theorem deadline_black (K : Nat) : alternating (deadline K)=true := by
  cases h : alternating K <;> simp [deadline,h,alternating]

/-- For a constant black driver, the exact first H1 witness is the
least western index where the initial half differs from the alternating row. -/
theorem constant_black_exact (X : Nat → Nat → Bool) (ex : Evolves (fun _ => true) X)
    (d : Nat) (first : First (X 0) alternating d) :
    (∀ t, t<d → X t 0=false) ∧ X d 0=true := by
  obtain ⟨before,last⟩ := first_observation ex stationary d 0 first
  constructor
  · intro t ht
    simpa only [Nat.zero_add,alternating] using before t ht
  · change X (0+d) 0≠false at last
    rw [Nat.zero_add] at last
    cases h : X d 0 <;> simp_all

theorem constant_black_breaks (X : Nat → Nat → Bool) (ex : Evolves (fun _ => true) X)
    (K : Nat) (finite : ∀ j, K≤j → X 0 j=false) :
    ∃ t, t≤deadline K ∧ X t 0=true := by
  have cutoff : K≤deadline K := by unfold deadline; split <;> omega
  have ne : X 0 (deadline K)≠alternating (deadline K) := by
    rw [finite _ cutoff,deadline_black]
    decide
  obtain ⟨d,le,first⟩ := first_of_mismatch _ _ _ ne
  exact ⟨d,le,(constant_black_exact X ex d first).2⟩

def step (b : Bool) (u : Nat → Bool) : Nat → Bool
  | 0 => xor (u 1) (u 0 || b)
  | j+1 => xor (u (j+2)) (u (j+1) || u j)

def simulate (w : Nat → Bool) (u : Nat → Bool) : Nat → Nat → Bool
  | 0 => u
  | t+1 => step (w t) (simulate w u t)

theorem simulate_evolves (w : Nat → Bool) (u : Nat → Bool) : Evolves w (simulate w u) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

/-- Truncating the alternating ray at the specified support limit attains
the deadline, so it is optimal over all western halves supported below K. -/
theorem constant_black_sharp (K : Nat) :
    ∃ X, Evolves (fun _ => true) X ∧ (∀ j, K≤j → X 0 j=false) ∧
      (∀ t, t<deadline K → X t 0=false) ∧ X (deadline K) 0=true := by
  let u (j : Nat) := if j<K then alternating j else false
  let X := simulate (fun _ => true) u
  have ex := simulate_evolves (fun _ => true) u
  have first : First (X 0) alternating (deadline K) := by
    constructor
    · intro j hj
      change (if j<K then alternating j else false)=alternating j
      by_cases small : j<K
      · rw [if_pos small]
      · rw [if_neg small]
        cases h : alternating K with
        | false =>
          have d : deadline K=K+1 := by simp [deadline,h]
          have eq : j=K := by omega
          rw [eq,h]
        | true =>
          have d : deadline K=K := by simp [deadline,h]
          omega
    · change (if deadline K<K then alternating (deadline K) else false)≠alternating (deadline K)
      have ge : K≤deadline K := by unfold deadline; split <;> omega
      rw [if_neg (by omega : ¬deadline K<K),deadline_black]
      decide
  refine ⟨X,ex,?_,constant_black_exact X ex _ first⟩
  intro j hj
  change (if j<K then alternating j else false)=false
  exact if_neg (by omega)

#print axioms first_observation
#print axioms first_of_mismatch
#print axioms constant_black_exact
#print axioms constant_black_breaks
#print axioms simulate_evolves
#print axioms constant_black_sharp
end W51.ForcedHalf
