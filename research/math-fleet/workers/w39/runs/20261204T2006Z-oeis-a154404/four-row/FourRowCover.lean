import FiniteRowCover

namespace FourRowCover

abbrev State := FiniteRowCover.State
abbrev start := FiniteRowCover.start
abbrev step := FiniteRowCover.step
abbrev advance := FiniteRowCover.advance
abbrev rowOK := FiniteRowCover.rowOK

def cellOK (M r : ℕ) (x : State) : Bool :=
  ((rowOK M r x.1 1 && rowOK M r x.1 2) && rowOK M r x.1 5) && rowOK M r x.1 14

def scan (M r : ℕ) : ℕ → State → Bool
  | 0, _ => true
  | k + 1, x => cellOK M r x && scan M r k (step M x)

structure Segment (M r : ℕ) (x y : State) (k : ℕ) : Prop where
  finish : advance M k x = y
  checked : scan M r k x = true

private theorem advance_add (M k l : ℕ) (x : State) :
    advance M (k + l) x = advance M l (advance M k x) := by
  induction k generalizing x with
  | zero => simp [advance, FiniteRowCover.advance]
  | succ k ih =>
    simpa only [Nat.succ_add, advance, FiniteRowCover.advance] using ih (step M x)

private theorem scan_add (M r k l : ℕ) (x : State) :
    scan M r (k + l) x = (scan M r k x && scan M r l (advance M k x)) := by
  induction k generalizing x with
  | zero => simp [scan, advance, FiniteRowCover.advance]
  | succ k ih =>
    simp only [Nat.succ_add, scan, advance, FiniteRowCover.advance, ih, Bool.and_assoc]

theorem Segment.append {M r k l : ℕ} {x y z : State}
    (a : Segment M r x y k) (b : Segment M r y z l) :
    Segment M r x z (k + l) := by
  constructor
  · rw [advance_add, a.finish, b.finish]
  · rw [scan_add, a.checked, a.finish, b.checked]
    <;> rfl

private theorem scan_at {M r k s : ℕ} {x : State}
    (hb : scan M r k x = true) (hs : s < k) :
    cellOK M r (advance M s x) = true := by
  induction k generalizing s x with
  | zero => omega
  | succ k ih =>
    have hab : cellOK M r x = true ∧ scan M r k (step M x) = true := by
      simpa only [scan, Bool.and_eq_true] using hb
    cases s with
    | zero => exact hab.1
    | succ s =>
      change cellOK M r (advance M s (step M x)) = true
      apply ih
      · exact hab.2
      · omega

private theorem checked_cycle {M r K : ℕ} {x : State} (hK : 0 < K)
    (seg : Segment M r x x K) (s : ℕ) : cellOK M r (advance M s x) = true := by
  refine Nat.strong_induction_on s ?_
  intro t ih
  by_cases ht : t < K
  · exact scan_at seg.checked ht
  · have hsplit : K + (t - K) = t := by omega
    have hreduce : advance M t x = advance M (t - K) x := by
      calc
        advance M t x = advance M (K + (t - K)) x :=
          congrArg (fun i => advance M i x) hsplit.symm
        _ = advance M (t - K) (advance M K x) := advance_add M K (t - K) x
        _ = advance M (t - K) x := by rw [seg.finish]
    rw [hreduce]
    exact ih (t - K) (by omega)

private def fibState (M s : ℕ) : State :=
  (Nat.fib s % M, Nat.fib (s + 1) % M)

private theorem fib_next (M s : ℕ) :
    step M (fibState M s) = fibState M (s + 1) := by
  apply Prod.ext
  · rfl
  · change (Nat.fib s % M + Nat.fib (s + 1) % M) % M =
      Nat.fib (s + 2) % M
    rw [Nat.fib_add_two]
    exact (Nat.add_mod (Nat.fib s) (Nat.fib (s + 1)) M).symm

private theorem initial_fib (M s : ℕ) :
    advance M s (start M) = fibState M s := by
  induction s with
  | zero => simp [start, FiniteRowCover.start, advance, FiniteRowCover.advance, fibState]
  | succ s ih =>
    calc
      advance M (s + 1) (start M) = advance M 1 (advance M s (start M)) :=
        advance_add M s 1 (start M)
      _ = step M (fibState M s) := by simp only [ih, advance, FiniteRowCover.advance]
      _ = fibState M (s + 1) := fib_next M s

theorem no_sum_of_cycle {M r K : ℕ} (_hM : 0 < M) (hr : r < M) (hK : 0 < K)
    (seg : Segment M r (start M) (start M) K) {n p s d : ℕ}
    (hn : n % M = r) (hp : Nat.Prime p) (ho : 2 < p) (hd : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 14) :
    n ≠ p + Nat.fib s + d := by
  have hy := checked_cycle hK seg s
  rw [initial_fib] at hy
  have allRows : ((rowOK M r (Nat.fib s % M) 1 = true ∧
      rowOK M r (Nat.fib s % M) 2 = true) ∧ rowOK M r (Nat.fib s % M) 5 = true) ∧
      rowOK M r (Nat.fib s % M) 14 = true := by
    simpa only [cellOK, fibState, Bool.and_eq_true] using hy
  have hrow : rowOK M r (Nat.fib s % M) d = true := by
    rcases hd with rfl | rfl | rfl | rfl
    · exact allRows.1.1.1
    · exact allRows.1.1.2
    · exact allRows.1.2
    · exact allRows.2
  let a := Nat.fib s % M
  let g := Nat.gcd ((r + M - ((a + d) % M)) % M) M
  have hcheck : 1 < g ∧ g ∣ M ∧ (a + d) % g = r % g ∧
      (g ≤ 2 ∨ (g + a + d) % M ≠ r) := of_decide_eq_true hrow
  intro heq
  have hnM : Nat.ModEq M n r := by
    change n % M = r % M
    rw [hn, Nat.mod_eq_of_lt hr]
  have hfM : Nat.ModEq M (Nat.fib s) a := (Nat.mod_modEq _ _).symm
  have hsmall : Nat.ModEq g (Nat.fib s + d) r :=
    ((hfM.of_dvd hcheck.2.1).add_right d).trans hcheck.2.2.1
  have hsum : Nat.ModEq g (p + (Nat.fib s + d)) (Nat.fib s + d) := by
    have hnr := (hnM.of_dvd hcheck.2.1).trans hsmall.symm
    simpa only [heq, Nat.add_assoc] using hnr
  have hp0 : Nat.ModEq g p 0 := by
    apply Nat.ModEq.add_right_cancel' (Nat.fib s + d)
    simpa only [Nat.zero_add] using hsum
  have hgp : g = p :=
    (hp.eq_one_or_self_of_dvd g (Nat.modEq_zero_iff_dvd.mp hp0)).resolve_left
      (by have h := hcheck.1; omega)
  rcases hcheck.2.2.2 with h2 | hbad
  · omega
  · apply hbad
    have hfinal : Nat.ModEq M (g + a + d) n := by
      rw [hgp, heq]
      exact (hfM.symm.add_left p).add_right d
    exact Eq.trans hfinal hn

end FourRowCover
