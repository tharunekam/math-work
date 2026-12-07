module

public import W51EdgeDegree
public import W51RightfulSpacetime

@[expose] public section
namespace W51.RightfulRate
open W51.RightfulReturn (R evolve)
open W51.RightfulSpacetime (Evolves represented)
open W51.EdgeDegree (Repeats Common later quantitative)

/-- Choose a fixed k. After k+1 initial clock doublings the certified
agreement increases by 2k+1 sites per subsequent k+1 doublings. -/
def guaranteed (k n : Nat) := 2+((n-(k+1))/(k+1))*(2*k+1)

private theorem large (k : Nat) : k<2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem arbitrary_row (q : Nat → Bool) (k n : Nat) (start : k+1≤n) :
    Common (R q) (guaranteed k n) n := by
  have dynamics : W51.EdgeDegree.Evolves (R q) := by intro j t; rfl
  have base : Common (R q) 2 1 := by
    intro j low t
    rcases (show j=0 ∨ j=1 by omega) with j0 | j1
    · subst j
      cases t <;> rfl
    · subst j
      change !(!(R q 1 t))=R q 1 t
      cases R q 1 t <;> rfl
  have clock : Common (R q) 2 (k+1) := fun j hj => later (base j hj) (by omega)
  exact quantitative (R q) dynamics (k+1) k n (large k) clock start

/-- The lower estimate is uniform in the initial row, the starting time and
the observed coordinate within the certified prefix. -/
theorem physical {S : Nat → Int → Bool} (step : Evolves S)
    (white : ∀ i, 0<i → S 0 i=false) (black : S 0 0=true)
    (k n t j : Nat) (start : k+1≤n) (inside : j<guaranteed k n) :
    S (t+2^n) ((↑(t+2^n) : Int)-j)=S t ((t : Int)-j) := by
  rw [←represented step white black (t+2^n) j,←represented step white black t j]
  exact arbitrary_row _ k n start j inside t

/-- An explicit additive error for the rate-two lower bound. Taking k of
order sqrt(n) gives an O(sqrt(n)) deficit. Holding k fixed first and then
letting it grow gives the uniform liminf lower bound 2. -/
theorem rate_deficit (k n : Nat) (start : k+1≤n) :
    2*n≤guaranteed k n+4*(k+1)+(n-(k+1))/(k+1) := by
  let m := (n-(k+1))/(k+1)
  let s := (n-(k+1))%(k+1)
  have parts : (k+1)*m+s=n-(k+1) := Nat.div_add_mod _ _
  have rem : s<k+1 := Nat.mod_lt _ (by omega)
  have form : n=k+1+m*(k+1)+s := by
    rw [Nat.mul_comm (k+1) m] at parts
    omega
  have identity : m*(2*k+1)+m=2*(m*(k+1)) := by
    simp only [Nat.mul_add,Nat.mul_one]
    rw [show m*(2*k)=2*(m*k) by ac_rfl]
    omega
  change 2*n≤(2+m*(2*k+1))+4*(k+1)+m
  omega

/-- Exponent reached after s adaptive blocks. The first values are 1, 3,
11 and 2059. This explicit recurrence removes any asymptotic convention. -/
def capacity : Nat → Nat
  | 0 => 1
  | s+1 => capacity s + 2^(capacity s)

private theorem capacity_lower : ∀ s, s+1≤capacity s
  | 0 => by decide
  | s+1 => by
    have before := capacity_lower s
    have power : 0<2^(capacity s) := Nat.two_pow_pos _
    rw [capacity]
    omega

private theorem initial_three (q : Nat → Bool) : Common (R q) 3 1 := by
  intro j inside t
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with h | h | h
  · subst j
    cases t <;> rfl
  · subst j
    exact W51.RightfulReturn.first_period q t
  · subst j
    exact W51.RightfulReturn.second_period q t

/-- If n fits within s successive block capacities, every normalized row,
at every time, returns on its first 2n+1−s cells after exactly 2^n ticks. -/
theorem adaptive (q : Nat → Bool) (s n : Nat) (pos : 1≤n) (bounded : n≤capacity s) :
    Common (R q) (2*n+1-s) n := by
  induction s generalizing n with
  | zero =>
    have eq : n=1 := by change n≤1 at bounded; omega
    subst n
    exact initial_three q
  | succ s ih =>
    by_cases previous : n≤capacity s
    · intro j inside
      exact ih n pos previous j (by omega)
    · let r := capacity s
      let k := n-r-1
      let w := 2*r+1-s
      have low : s+1≤r := capacity_lower s
      have grow : r<n := by dsimp [r]; omega
      have high : n≤r+2^r := bounded
      have small : k<2^r := by dsimp [k]; omega
      have two : 2≤w := by dsimp [w]; omega
      have old : Common (R q) w r := ih r (by omega) (Nat.le_refl _)
      have ev : W51.EdgeDegree.Evolves (R q) := by intro j t; rfl
      have more := W51.EdgeDegree.extend_block (R q) ev w r k two small old
      have clock : r+(k+1)=n := by dsimp [k]; omega
      have span : w+(2*k+1)=2*n+1-(s+1) := by dsimp [w,k]; omega
      simpa only [clock,span] using more

theorem adaptive_physical {S : Nat → Int → Bool} (step : Evolves S)
    (white : ∀ i, 0<i → S 0 i=false) (black : S 0 0=true)
    (s n t j : Nat) (positive : 1≤n) (bounded : n≤capacity s) (inside : j<2*n+1-s) :
    S (t+2^n) ((↑(t+2^n) : Int)-j)=S t ((t : Int)-j) := by
  rw [←represented step white black (t+2^n) j,←represented step white black t j]
  exact adaptive _ s n positive bounded j inside t

#print axioms adaptive
#print axioms adaptive_physical
#print axioms arbitrary_row
#print axioms physical
#print axioms rate_deficit
end W51.RightfulRate
