module
public import Init

@[expose] public section

namespace Erdos28.PrefixCutoff

/-- A prefix lists its chosen integers in reverse order. Bit j in sums means
that some pair already sums to j. The two counters record repetitions among
unordered pairs, over all sums and over odd sums, respectively. -/
structure Prefix where
  points : List Nat
  mask : Nat
  sums : Nat
  totalRepeats : Nat
  oddRepeats : Nat
deriving Inhabited

def empty : Prefix := ⟨[], 0, 0, 0, 0⟩

def countHits (sums n : Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | a :: as =>
    let rest := countHits sums n as
    if sums.testBit (n+a) then
      (rest.1 + 1, rest.2 + (n+a)%2)
    else rest

def insert (n : Nat) (p : Prefix) : Prefix :=
  let h := countHits p.sums n p.points
  ⟨n :: p.points, p.mask ||| (1 <<< n),
    p.sums ||| (p.mask <<< n) ||| (1 <<< (2*n)),
    p.totalRepeats + h.1, p.oddRepeats + h.2⟩

def permitted (p : Prefix) : Bool :=
  decide (p.totalRepeats ≤ 22 ∧ p.oddRepeats ≤ 5)

/-- Exhaust all increasing selections for the next fuel positions. A skipped
position must already be a sum of earlier elements. -/
def feasible : Nat → Nat → Prefix → Bool
  | 0, _, p => permitted p
  | fuel+1, n, p =>
    permitted p &&
    ((p.sums.testBit n && feasible fuel (n+1) p) ||
      feasible fuel (n+1) (insert n p))

def follow (choose : Nat → Bool) : Nat → Prefix
  | 0 => empty
  | n+1 => if choose n then insert n (follow choose n) else follow choose n

def coversStep (choose : Nat → Bool) (n : Nat) : Prop :=
  choose n = true ∨ (follow choose n).sums.testBit n = true

theorem exhaustive (choose : Nat → Bool) (fuel n : Nat)
    (legal : ∀ i, n ≤ i → i ≤ n+fuel → permitted (follow choose i) = true)
    (covers : ∀ i, n ≤ i → i < n+fuel → coversStep choose i) :
    feasible fuel n (follow choose n) = true := by
  induction fuel generalizing n with
  | zero => exact legal n (by omega) (by omega)
  | succ f ih =>
    have ok := legal n (by omega) (by omega)
    have tail := ih (n+1) (by intro i hi1 hi2; exact legal i (by omega) (by omega))
      (by intro i hi1 hi2; exact covers i (by omega) (by omega))
    cases h : choose n with
    | false =>
      have skip := (covers n (by omega) (by omega)).resolve_left (by simp [h])
      simp [follow, h] at tail
      simp [feasible, ok, skip, tail]
    | true =>
      simp [follow, h] at tail
      simp [feasible, ok, tail]

theorem total_mono (choose : Nat → Bool) (i j : Nat) (h : i ≤ j) :
    (follow choose i).totalRepeats ≤ (follow choose j).totalRepeats := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    simp only [follow]
    split <;> simp [insert]

theorem odd_mono (choose : Nat → Bool) (i j : Nat) (h : i ≤ j) :
    (follow choose i).oddRepeats ≤ (follow choose j).oddRepeats := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    simp only [follow]
    split <;> simp [insert]

/-- The two budgets cannot persist through the interval 0,...,61. -/
theorem violations_of_closed {horizon : Nat}
    (closed : feasible horizon 0 empty = false) (choose : Nat → Bool)
    (covers : ∀ i < horizon, coversStep choose i) :
    22 < (follow choose horizon).totalRepeats ∨ 5 < (follow choose horizon).oddRepeats := by
  apply Classical.byContradiction
  intro h
  have bounds : (follow choose horizon).totalRepeats ≤ 22 ∧
      (follow choose horizon).oddRepeats ≤ 5 := by omega
  have bad := exhaustive choose horizon 0
    (fun i _ hi => by
      rw [Nat.zero_add] at hi
      simp only [permitted, decide_eq_true_eq]
      exact ⟨Nat.le_trans (total_mono _ _ _ hi) bounds.1,
        Nat.le_trans (odd_mono _ _ _ hi) bounds.2⟩)
    (fun i _ hi => covers i (by simpa only [Nat.zero_add] using hi))
  have positive : feasible horizon 0 empty = true := bad
  exact Bool.noConfusion (closed.symm.trans positive)

end Erdos28.PrefixCutoff
