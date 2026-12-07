import TerminalFixedPoints

/-!
# Exact first hitting times for all starting values in a forward trajectory

A cut `a` for a threshold `b` is certified by evaluating the monotone map at
`a`, and at `a - 1` whenever `a > 1`. Closing the cuts backwards from a
fixed terminal supplies a classification for every positive starting value.
-/

namespace W854.Basin

open W854.ExactTerminal

def Boundary (k a b : ℕ) : Prop :=
  b ≤ step k a ∧ (a = 1 ∨ step k (a - 1) < b)

def Checked (k b : ℕ) : List ℕ → Prop
  | [] => True
  | a :: rest => Boundary k a b ∧ Checked k a rest

def cut (b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => b
  | _ :: _, 0 => b
  | a :: rest, n + 1 => cut a rest n

theorem preimage {k a b x : ℕ} (hx : 0 < x) (row : Boundary k a b) :
    b ≤ step k x ↔ a ≤ x := by
  obtain ⟨enough, previous⟩ := row
  constructor
  · intro hit
    by_contra! earlier
    rcases previous with one | small
    · omega
    · have h := step_mono k (show x ≤ a - 1 by omega)
      omega
  · exact fun h => enough.trans (step_mono k h)

theorem iterate_positive (k n : ℕ) {x : ℕ} (hx : 0 < x) : 0 < (step k)^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans_le (le_max_left _ _)

theorem threshold {k t x : ℕ} (rows : List ℕ) (table : Checked k t rows)
    (n : ℕ) (size : n ≤ rows.length) (hx : 0 < x) :
    t ≤ (step k)^[n] x ↔ cut t rows n ≤ x := by
  induction rows generalizing t n with
  | nil =>
    have eq : n = 0 := by simpa using size
    subst n
    exact Iff.rfl
  | cons a rest ih =>
    obtain ⟨row, tail⟩ := table
    cases n with
    | zero => exact Iff.rfl
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact (preimage (iterate_positive k n hx) row).trans
        (ih (t := a) (n := n) tail (Nat.le_of_succ_le_succ size))

theorem iterate_upper {k t x : ℕ} (fixed : step k t = t) (upper : x ≤ t) (n : ℕ) :
    (step k)^[n] x ≤ t := by
  induction n with
  | zero => exact upper
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_mono k ih).trans fixed.le

theorem hits_iff {k t x : ℕ} (fixed : step k t = t) (rows : List ℕ)
    (table : Checked k t rows) (n : ℕ) (size : n ≤ rows.length)
    (positive : 0 < x) (upper : x ≤ t) :
    (step k)^[n] x = t ↔ cut t rows n ≤ x := by
  have eq := threshold rows table n size positive
  exact ⟨fun hit => eq.mp hit.ge, fun h => le_antisymm (iterate_upper fixed upper n) (eq.mpr h)⟩

theorem first_in_range {k t x : ℕ} (fixed : step k t = t) (rows : List ℕ)
    (table : Checked k t rows) (n : ℕ) (size : n + 1 ≤ rows.length)
    (positive : 0 < x) (upper : x ≤ t)
    (entered : cut t rows (n + 1) ≤ x) (outside : x < cut t rows n) :
    IsLeast {j : ℕ | (step k)^[j] x = t} (n + 1) := by
  refine ⟨(hits_iff fixed rows table (n + 1) size positive upper).mpr entered, ?_⟩
  intro j hj
  by_contra! small
  have le : j ≤ n := by omega
  have stationary (m : ℕ) : (step k)^[m] t = t := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, fixed]
  have previous : (step k)^[n] x = t := by
    calc
      (step k)^[n] x = (step k)^[(n - j) + j] x := by rw [Nat.sub_add_cancel le]
      _ = (step k)^[n-j] ((step k)^[j] x) := Function.iterate_add_apply _ _ _ _
      _ = t := by rw [show (step k)^[j] x = t from hj, stationary]
  exact (Nat.not_le_of_lt outside) ((hits_iff fixed rows table n (by omega) positive upper).mp previous)

theorem boundary_from_ranks (k a b ra rb : ℕ)
    (at_a : Nat.primeCounting' (k * (a + 1322164) - 20868473) = ra)
    (before_a : a = 1 ∨ Nat.primeCounting' (k * ((a - 1) + 1322164) - 20868473) = rb)
    (enough : b ≤ max a (min 1748116320732 (ra + 1)) := by decide)
    (small : a = 1 ∨ max (a - 1) (min 1748116320732 (rb + 1)) < b := by decide) :
    Boundary k a b := by
  refine ⟨?_, ?_⟩
  · unfold step
    rw [at_a]
    exact enough
  · rcases before_a with one | hb
    · exact Or.inl one
    · rcases small with one | hs
      · exact Or.inl one
      · right
        unfold step
        rw [hb]
        exact hs

end W854.Basin

#print axioms W854.Basin.threshold
#print axioms W854.Basin.hits_iff
#print axioms W854.Basin.first_in_range
