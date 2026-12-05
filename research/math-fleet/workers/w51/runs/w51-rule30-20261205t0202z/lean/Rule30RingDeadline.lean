import Rule30FiniteDeadline

/-! The alternating six-tick center and mask 111010 occur on an 84-cell
Rule 30 ring. In each phase a black reference cell lies at most six cells
beyond any specified western extent. Finite left reconstruction therefore
limits how long those two observations can agree with the singleton. -/

namespace W51.RingDeadline

open W51.WestInverse W51.Rule30Strip

/-- Chronological bits 101010 starting at phase zero. -/
def center (p : Fin 6) : Bool := (21 : ℕ).testBit p.val

/-- Chronological bits 111010 starting at phase zero. -/
def mask (p : Fin 6) : Bool := (23 : ℕ).testBit p.val

/-- Bit `d` encodes the cell at western depth `d` on the 84-cell ring. -/
def cell (p : Fin 6) (d : Fin 84) : Bool :=
  let row : ℕ := match p.val with
    | 0 => 0x32086fbd12976b88b3bc7
    | 1 => 0xef1cc821bef44a5dae22c
    | 2 => 0x88b3bc732086fbd12976b
    | 3 => 0x5dae22cef1cc821bef44a
    | 4 => 0xd12976b88b3bc732086fb
    | _ => 0x1bef44a5dae22cef1cc82
  row.testBit d.val

theorem ring_profile : ∀ p : Fin 6, center p = cell p 0 ∧
    mask p = (cell p 0 || cell p 83) ∧ cell p 1 = xor (center (p+1)) (mask p) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem ring_rule : ∀ (p : Fin 6) (d : Fin 84),
    cell p (d+2) = xor (cell (p+1) (d+1)) (cell p (d+1) || cell p d) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem black_within_six : ∀ (p : Fin 6) (j : Fin 84), ∃ b : Fin 6,
    cell p (j + ((b.val+1 : ℕ) : Fin 84)) = true := by
  decide

private theorem reconstruct (c e : ℕ → Bool) (q : Fin 6) (K d s : ℕ)
    (clock : ∀ i ≤ K, c i = center (q+(i : Fin 6)))
    (seen : ∀ i < K, (c i || e i) = mask (q+(i : Fin 6)))
    (bound : s+d ≤ K) : decode c e d s = cell (q+(s : Fin 6)) (d : Fin 84) := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    cases d with
    | zero =>
      exact (clock s (by omega)).trans (ring_profile _).1
    | succ d =>
      cases d with
      | zero =>
        change xor (c (s+1)) (c s || e s) = cell (q+(s : Fin 6)) 1
        rw [clock (s+1) (by omega), seen s (by omega)]
        simpa [Nat.cast_add, add_assoc] using (ring_profile (q+(s : Fin 6))).2.2.symm
      | succ k =>
        change decode c e (k+2) s = cell (q+(s : Fin 6)) ((k+2 : ℕ) : Fin 84)
        rw [decode_two, ih (k+1) (by omega) (s+1) (by omega),
          ih (k+1) (by omega) s (by omega), ih k (by omega) s (by omega)]
        simpa [Nat.cast_add, add_assoc] using (ring_rule (q+(s : Fin 6)) (k : Fin 84)).symm

/-- A white initial vacuum beyond depth `w` excludes the specified pair
of finite ring observations in any phase. -/
theorem vacuum_deadline (c e : ℕ → Bool) (w : ℕ) (q : Fin 6)
    (vacuum : ∀ d > w, decode c e d 0 = false)
    (clock : ∀ i ≤ w+6, c i = center (q+(i : Fin 6))) :
    ∃ i < w+6, (c i || e i) ≠ mask (q+(i : Fin 6)) := by
  classical
  by_contra absent
  have seen (i : ℕ) (hi : i < w+6) : (c i || e i) = mask (q+(i : Fin 6)) :=
    Classical.byContradiction fun bad => absent ⟨i, hi, bad⟩
  obtain ⟨b, hb⟩ := black_within_six q (w : Fin 84)
  let d := w+(b.val+1)
  have hd : d ≤ w+6 := by dsimp [d]; have := b.isLt; omega
  have white := vacuum d (by dsimp [d]; omega)
  have hit := reconstruct c e q (w+6) d 0 clock seen (by omega)
  have black : cell (q+((0 : ℕ) : Fin 6)) (d : Fin 84) = true := by
    simpa [d, Nat.cast_add] using hb
  rw [white, black] at hit
  cases hit

/-- At singleton age N the center cannot match the alternating ring through
offset N+6 while its masked trace matches 111010 at every earlier offset. -/
theorem singleton_deadline (N : ℕ) (q : Fin 6)
    (clock : ∀ i ≤ N+6, Rule30.centerColumn (N+i) = center (q+(i : Fin 6))) :
    ∃ i < N+6, (Rule30.centerColumn (N+i) || Rule30.state (N+i) 1) ≠
      mask (q+(i : Fin 6)) := by
  apply vacuum_deadline (fun i => Rule30.centerColumn (N+i))
    (fun i => Rule30.state (N+i) 1) N q _ clock
  intro d hd
  rw [decode_true N d 0, Nat.add_zero]
  exact left_exterior N _ (by omega)

/-- At width 71 in phase zero, the first reference hit is six cells beyond. -/
theorem gap_at_71 : (∀ i : Fin 5, cell 0 ((72+i.val : ℕ) : Fin 84) = false) ∧
    cell 0 77 = true := by decide

end W51.RingDeadline
