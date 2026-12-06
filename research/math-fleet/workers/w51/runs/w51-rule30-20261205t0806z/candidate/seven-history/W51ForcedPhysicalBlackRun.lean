import W51ForcedRunJump

/-! Apply the black-run arithmetic directly to any actual two-sided
Rule 30 orbit with a finite western row at the observed time. The
singleton-center valuation is contained in onebluecloud's sponsor
module Rule30RunReadoutFactors; its integer includes the center bit.
The last theorem gives the entire row at the following white tick. -/
namespace W51.PhysicalBlackRun

open W51.ForcedPacked W51.ForcedRunClock W51.ForcedRunResidue W51.ForcedRunJump

def drive (s : Nat → Int → Bool) (T : Nat) (c : Int) (t : Nat) := s (T+t) c
def west (s : Nat → Int → Bool) (T : Nat) (c : Int) (t j : Nat) :=
  s (T+t) (c-((j+1 : Nat) : Int))

def packed (s : Nat → Int → Bool) (T : Nat) (c : Int) (K : Nat) :=
  W51.SevenHistory.pack (west s T c 0) K 0

private theorem initial (s : Nat → Int → Bool) (T : Nat) (c : Int) (K : Nat)
    (finite : ∀ j, K≤j → west s T c 0 j=false) :
    ∀ j, west s T c 0 j=(packed s T c K).testBit j := by
  intro j
  by_cases low : j<K
  · have eq := W51.SevenHistory.packed_value (west s T c 0) K 0 j low
    simpa only [packed,Nat.zero_add] using eq.symm
  · have bound : packed s T c K<2^j := Nat.lt_of_lt_of_le
      (W51.SevenHistory.packed_bound _ _ _) (Nat.pow_le_pow_of_le (by decide) (by omega))
    rw [finite _ (by omega),Nat.testBit_lt_two_pow bound]

private theorem half (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s) (T : Nat) (c : Int) :
    W51.ForcedHalf.Evolves (drive s T c) (west s T c) := by
  constructor
  · intro t
    have eq := ev (T+t) (c-1)
    rw [show c-1-1=c-2 by omega,show c-1+1=c by omega] at eq
    exact eq
  · intro t j
    let b := c-((j+2 : Nat) : Int)
    have eq := ev (T+t) b
    have l : b-1=c-((j+3 : Nat) : Int) := by dsimp only [b]; omega
    have r : b+1=c-((j+1 : Nat) : Int) := by dsimp only [b]; omega
    rw [l,r] at eq
    exact eq

theorem west_rows (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (n : Nat) (init : ∀ j, west s T c 0 j=n.testBit j) :
    ∀ t j, west s T c t j=cells (drive s T c) n t j :=
  W51.ForcedWordReduction.from_initial _ _ _ (half s ev T c) init

private theorem no_equal (a b v : Bool) (update : v=xor a (true || b)) : a≠v := by
  cases a <;> cases b <;> simp_all

private theorem safe (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (K : Nat) (finite : ∀ j, K≤j → west s T c 0 j=false) :
    ∀ t, ¬Hit (drive s T c) (packed s T c K) t := by
  intro t hit
  have eq : drive s T c (t+1)=xor (west s T c t 0) (drive s T c t || s (T+t) (c+1)) := ev (T+t) c
  rw [hit.1] at eq
  have real := W51.ForcedWordReduction.from_initial (drive s T c) (west s T c)
    (packed s T c K) (half s ev T c) (initial s T c K finite) t 0
  exact no_equal _ _ _ eq (real.trans hit.2)

private theorem length_unique (w : Nat → Bool) (a b : Nat) (first : Run w 0 a)
    (second : Run w 0 b) : a=b := by
  by_cases lt : a<b
  · have black := second.1 (a+1) (by omega)
    have white := first.2
    simp only [Nat.zero_add] at black white
    rw [white] at black
    contradiction
  · by_cases gt : b<a
    · have black := first.1 (b+1) (by omega)
      have white := second.2
      simp only [Nat.zero_add] at black white
      rw [white] at black
      contradiction
    · omega

/-- At any black site, the exact remaining length equals one plus the
2-adic order of three times the finite western seed plus two. It is
independent of the entire eastern half of the observed row. -/
theorem exact_clock (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (K d : Nat) (finite : ∀ j, K≤j → west s T c 0 j=false)
    (active : s T c=true) :
    Run (drive s T c) 0 d ↔ Exact (3*packed s T c K+2) d := by
  let n := packed s T c K
  have make (j : Nat) (val : Exact (3*n+2) j) : Run (drive s T c) 0 j :=
    forced_duration (drive s T c) n 0 j active val (safe s ev T c K finite)
  constructor
  · intro real
    obtain ⟨j,val⟩ := exact_order_exists (3*n+2) (by omega)
    have eq := length_unique _ j d (make j val) real
    exact eq ▸ val
  · exact make d

theorem remainder (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (K d : Nat) (finite : ∀ j, K≤j → west s T c 0 j=false)
    (active : s T c=true) :
    Run (drive s T c) 0 d ↔ packed s T c K%2^(d+1)=base d :=
  (exact_clock s ev T c K d finite active).trans (exact_residue _ _)

/-- The whole western half at the next white tick has this explicit
integer representation; the eastern initial condition is unrestricted. -/
theorem next_white_row (s : Nat → Int → Bool) (ev : W51.SevenHistory.Evolves s)
    (T : Nat) (c : Int) (K d q : Nat) (finite : ∀ j, K≤j → west s T c 0 j=false)
    (active : s T c=true) (row : packed s T c K=lift d q) :
    Run (drive s T c) 0 d ∧ ∀ j, west s T c (d+1) j=(burst d q).testBit j := by
  have low : packed s T c K%2^(d+1)=base d := by
    rw [row,lift,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (base_lt d)]
  have run := (remainder s ev T c K d finite active).mpr low
  have endState := driven_state (drive s T c) (packed s T c K) 0 d q run row
  refine ⟨run,?_⟩
  intro j
  have real := W51.ForcedWordReduction.from_initial (drive s T c) (west s T c)
    (packed s T c K) (half s ev T c) (initial s T c K finite) (d+1) j
  have eq : rows (drive s T c) (packed s T c K) (d+1)=burst d q := by
    simpa only [Nat.zero_add] using endState
  exact real.trans (congrArg (fun x : Nat => x.testBit j) eq)

#print axioms west_rows
#print axioms exact_clock
#print axioms remainder
#print axioms next_white_row
end W51.PhysicalBlackRun
