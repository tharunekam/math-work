import W51WallTwoPhaseJump
import W51ForcedEcho

/-! The sponsor's period-two golden constraint forbids adjacent white
odd-time outputs. For a finite half passing that constraint and the
even-time black constraint, every alternating-reference block has four
ticks, and a stationary-reference block forces all subsequent blocks
to be stationary. A moving-edge discrepancy limits the length of the
initial alternating transient logarithmically in the finite seed.
The residual stationary-only return-map mortality is left open. -/
namespace W51.WallJumpGolden

open W51.ForcedHalf W51.ForcedPacked W51.WallTwoPhaseValuation W51.WallTwoPhaseJump

def Golden (n : Nat) := ∀ t, t%2=1 → signal n t=false → signal n (t+2)=true
def Stationary (n : Nat) := n.testBit 1=false
def Switched (n : Nat) := n.testBit 1=true
def template (t : Nat) := decide (t%4≠1)

theorem jump_signal (n i : Nat) : signal (jump n) i=signal n (depth n+1+i) := by
  have evolve (k : Nat) : rows (fun _ => false) (jump n) k=
      rows (fun _ => false) n (depth n+1+k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (tick false) ih
  exact congrArg (fun y : Nat => y.testBit 0) (evolve i)

private theorem first_step (n : Nat) (safe : Safe n) : signal n 1= !n.testBit 1 := by
  have start := safe 0 (by decide)
  have e := (W51.ForcedPacked.physical (fun _ => false) n).1 0
  change signal n 1=xor (n.testBit 1) (signal n 0 || false) at e
  rw [start] at e
  cases h : n.testBit 1 <;> simpa only [h] using e

theorem tail_conditions (n : Nat) (safe : Safe n) (gold : Golden n) :
    Safe (jump n) ∧ Golden (jump n) := by
  obtain ⟨live,tail⟩ := (step_iff n).mp safe
  refine ⟨tail,?_⟩
  intro t odd white
  rw [jump_signal] at white ⊢
  have parity := live.2
  exact gold _ (by omega) white

theorem minimum_depth (n : Nat) (safe : Safe n) : 3≤depth n := by
  have live := ((step_iff n).mp safe).1
  obtain ⟨_,stop⟩ := first_change n (depth n) live.1 (depth_exact n live.1).1 (depth_exact n live.1).2
  have odd := live.2
  apply Classical.byContradiction
  intro small
  have one : depth n=1 := by omega
  rw [one] at stop
  apply stop
  change signal n 1=expected n 1
  rw [first_step n safe]
  unfold expected
  cases n.testBit 1 <;> rfl

/-- The only alternating-reference block compatible with the golden
condition has discrepancy depth three and advances four ticks. -/
theorem switched_depth (n : Nat) (safe : Safe n) (gold : Golden n) (on : Switched n) :
    depth n=3 := by
  have positive := ((step_iff n).mp safe).1.1
  obtain ⟨before,_⟩ := first_change n (depth n) positive (depth_exact n positive).1 (depth_exact n positive).2
  have third := gold 1 (by decide) (by rw [first_step n safe,on] <;> rfl)
  have lower := minimum_depth n safe
  apply Classical.byContradiction
  intro ne
  have e := before 3 (by omega)
  change signal n 3=expected n 3 at e
  rw [show expected n 3=false by unfold expected; rw [on] <;> rfl] at e
  exact Bool.noConfusion (e.symm.trans third)

theorem stationary_persists (n : Nat) (safe : Safe n) (gold : Golden n) (off : Stationary n) :
    Stationary (jump n) := by
  have live := ((step_iff n).mp safe).1
  obtain ⟨_,stop⟩ := first_change n (depth n) live.1 (depth_exact n live.1).1 (depth_exact n live.1).2
  have white : signal n (depth n)=false := by
    change signal n (depth n)≠expected n (depth n) at stop
    rw [show expected n (depth n)=true by unfold expected; rw [off] <;> rfl] at stop
    cases h : signal n (depth n) with
    | false => rfl
    | true => exact False.elim (stop h)
  have black := gold _ live.2 white
  have next := first_step (jump n) ((step_iff n).mp safe).2
  rw [jump_signal,show depth n+1+1=depth n+2 by omega,black] at next
  unfold Stationary
  cases h : (jump n).testBit 1 with
  | false => rfl
  | true => exact Bool.noConfusion (next.trans (congrArg Bool.not h))

private theorem first_four (n : Nat) (safe : Safe n) (gold : Golden n) (on : Switched n)
    (t : Nat) (ht : t<4) : signal n t=template t := by
  have first : signal n 1=false := by rw [first_step n safe,on] <;> rfl
  have third := gold 1 (by decide) first
  have cases4 : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases cases4 with h|h|h|h <;> subst t
  · exact safe 0 (by decide)
  · exact first
  · exact safe 2 (by decide)
  · exact third

theorem switched_prefix (n B : Nat) (safe : Safe n) (gold : Golden n)
    (all : ∀ i, i<B → Switched (chain n i)) :
    ∀ t, t<4*B → signal n t=template t := by
  induction B generalizing n with
  | zero => intro t ht; omega
  | succ B ih =>
    intro t ht
    have on : Switched n := all 0 (by omega)
    by_cases h : t<4
    · exact first_four n safe gold on t h
    · let i := t-4
      have off : 4+i=t := by dsimp only [i]; omega
      have rest := tail_conditions n safe gold
      have e := ih (jump n) rest.1 rest.2 (fun j hj => all (j+1) (by omega)) i (by omega)
      rw [jump_signal,switched_depth n safe gold on] at e
      change signal n (4+i)=template i at e
      rw [←off]
      exact e.trans (show template i=template (4+i) by unfold template; rw [show (4+i)%4=i%4 by omega])

/-- By the first B accelerated blocks some stationary reference must
occur whenever their four-tick windows exceed the moving-edge bound. -/
theorem stationary_by (n B : Nat) (safe : Safe n) (gold : Golden n) (budget : n.log2+8<4*B) :
    ∃ i, i<B ∧ Stationary (chain n i) := by
  classical
  apply Classical.byContradiction
  intro none
  have all (i : Nat) (hi : i<B) : Switched (chain n i) := by
    cases h : (chain n i).testBit 1 with
    | true => rfl
    | false => exact False.elim (none ⟨i,hi,h⟩)
  have positive := ((step_iff n).mp safe).1.1
  let X := cells (fun _ => false) n
  have on : X 0 n.log2=true := Nat.testBit_log2 (Nat.ne_of_gt positive)
  have beyond (j : Nat) (hj : n.log2<j) : X 0 j=false :=
    Nat.testBit_lt_two_pow ((Nat.log2_lt (Nat.ne_of_gt positive)).mp hj)
  rcases W51.PairEcho.pair_defect (W51.ForcedPacked.physical (fun _ => false) n)
      n.log2 on beyond 0 4 (by decide) with bad|diff
  · obtain ⟨_,_,ne⟩ := bad; exact ne rfl
  · obtain ⟨i,le,ne⟩ := diff
    apply ne
    change signal n (0+i)=signal n (4+i)
    rw [Nat.zero_add,switched_prefix n B safe gold all i (by omega),
      switched_prefix n B safe gold all (4+i) (by omega)]
    unfold template
    rw [show (4+i)%4=i%4 by omega]

theorem chain_conditions (n : Nat) (safe : Safe n) (gold : Golden n) (k : Nat) :
    Safe (chain n k) ∧ Golden (chain n k) := by
  induction k generalizing n with
  | zero => exact ⟨safe,gold⟩
  | succ k ih =>
    have rest := tail_conditions n safe gold
    exact ih (jump n) rest.1 rest.2

theorem stationary_chain (n : Nat) (safe : Safe n) (gold : Golden n) (off : Stationary n) (k : Nat) :
    Stationary (chain n k) ∧ Live (chain n k) := by
  induction k generalizing n with
  | zero => exact ⟨off,((step_iff n).mp safe).1⟩
  | succ k ih =>
    have rest := tail_conditions n safe gold
    exact ih (jump n) rest.1 rest.2 (stationary_persists n safe gold off)

def clock (n : Nat) := halves (3*n+1) (3*n+1)
def advance (n : Nat) := rows (fun _ => false) n (clock n+1)
def iter (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => iter (advance n) k

theorem stationary_return (n : Nat) (safe : Safe n) (gold : Golden n) (off : Stationary n) :
    ∀ k, 0<iter n k ∧ (iter n k).testBit 1=false ∧ 3≤clock (iter n k) ∧ clock (iter n k)%2=1 := by
  intro k
  induction k generalizing n with
  | zero =>
    have m : depth n=clock n := by unfold depth clock marker; rw [off] <;> rfl
    have live := ((step_iff n).mp safe).1
    exact ⟨live.1,off,m ▸ minimum_depth n safe,m ▸ live.2⟩
  | succ k ih =>
    have same : jump n=advance n := by unfold jump advance depth clock marker; rw [off] <;> rfl
    have rest := tail_conditions n safe gold
    change 0<iter (advance n) k ∧ _
    rw [←same]
    exact ih (jump n) rest.1 rest.2 (stationary_persists n safe gold off)

theorem finite_seed_reduction (n : Nat) (safe : Safe n) (gold : Golden n) :
    ∃ seed, ∀ k, 0<iter seed k ∧ (iter seed k).testBit 1=false ∧
      3≤clock (iter seed k) ∧ clock (iter seed k)%2=1 := by
  obtain ⟨i,_,off⟩ := stationary_by n (n.log2+9) safe gold (by omega)
  have atI := chain_conditions n safe gold i
  exact ⟨chain n i,stationary_return _ atI.1 atI.2 off⟩

#print axioms jump_signal
#print axioms tail_conditions
#print axioms minimum_depth
#print axioms switched_depth
#print axioms stationary_persists
#print axioms switched_prefix
#print axioms stationary_by
#print axioms stationary_chain
#print axioms stationary_return
#print axioms finite_seed_reduction
end W51.WallJumpGolden
