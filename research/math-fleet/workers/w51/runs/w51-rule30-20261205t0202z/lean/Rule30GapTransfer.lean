import Rule30FourMode
import Rule30MaskedDeadline

/-! # From ranked block observations to exclusion of a periodic gap stream

The center word in each block is `101011` followed by a variable number of
white ticks. A natural-valued rank stabilizes along an infinite stream. After
stabilization, the hidden modes agree along two complete block tails starting
at the same gap phase. Their common block lengths align the physical samples.
-/

namespace W51.RankedMixture

/-- The core `101011` in chronological order, with all later ticks white. -/
def pulse (j : ℕ) : Bool := decide (j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 5)

/-- The ten masked bits supplied by a mode, followed by solid masked output. -/
def visible (m : Mode) (j : ℕ) : Bool :=
  if j < 10 then (reading m).testBit j else true

/-- Elapsed time at the start of block `b`, for the given white gap lengths. -/
def cut (gaps : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => cut gaps b + (6 + gaps b)

/-- The actual singleton center has the prescribed block trace from age `N`. -/
def follows (N : ℕ) (gaps : ℕ → ℕ) : Prop :=
  ∀ b j : ℕ, j < 6 + gaps b → Rule30.centerColumn (N + cut gaps b + j) = pulse j

private theorem eventually_flat (r : ℕ → ℕ) (down : ∀ k, r (k+1) ≤ r k) :
    ∃ B : ℕ, ∀ b ≥ B, r (b+1) = r b := by
  classical
  have ex : ∃ v, ∃ k, r k = v := ⟨r 0, 0, rfl⟩
  obtain ⟨B, hB⟩ := Nat.find_spec ex
  have low (k : ℕ) : r B ≤ r k := by
    rw [hB]
    exact Nat.find_min' ex ⟨k, rfl⟩
  have flat (s : ℕ) : r (B+s) = r B := by
    induction s with
    | zero => rfl
    | succ s ih => exact Nat.le_antisymm ((down (B+s)).trans ih.le) (low _)
  refine ⟨B, fun b hb => ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact (flat (s+1)).trans (flat s).symm

/-- Equal gap futures put each elapsed time in the same relative block and tick. -/
private theorem aligned_ticks (gaps : ℕ → ℕ) (a c : ℕ)
    (same : ∀ d, gaps (a+d) = gaps (c+d)) (k : ℕ) :
    ∃ d j : ℕ, j < 6 + gaps (a+d) ∧
      cut gaps a + k = cut gaps (a+d) + j ∧ cut gaps c + k = cut gaps (c+d) + j := by
  induction k with
  | zero => exact ⟨0, 0, by omega, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨d, j, hj, ha, hc⟩ := ih
    by_cases insideBlock : j+1 < 6 + gaps (a+d)
    · exact ⟨d, j+1, insideBlock, by omega, by omega⟩
    · have eqGap := same d
      refine ⟨d+1, 0, by omega, ?_, ?_⟩
      · change cut gaps a + (k+1) = (cut gaps (a+d) + (6 + gaps (a+d))) + 0
        omega
      · change cut gaps c + (k+1) = (cut gaps (c+d) + (6 + gaps (c+d))) + 0
        omega

/-- A block certificate for the physical center and its masked eastern neighbor
excludes any periodic choice of gaps to which the certificate applies. -/
theorem excludes_of_certificate (N p : ℕ) (gaps rank : ℕ → ℕ) (mode : ℕ → Mode)
    (hp : 0 < p) (period : ∀ b, gaps (b+p) = gaps b)
    (certificate : follows N gaps → ∀ b, rank (b+1) ≤ rank b ∧
      (rank (b+1) = rank b →
        nextMode (category (gaps b)) (mode b) (mode (b+1)) = true ∧
        ∀ j < 6 + gaps b, (Rule30.centerColumn (N + cut gaps b + j) ||
          Rule30.state (N + cut gaps b + j) 1) = visible (mode b) j)) :
    ¬ follows N gaps := by
  intro wall
  have step := certificate wall
  obtain ⟨B, flat⟩ := eventually_flat rank (fun b => (step b).1)
  have stable (b : ℕ) (hb : B ≤ b) := (step b).2 (flat b hb)
  obtain ⟨i, l, hil, modes⟩ := periodic_modes (fun b => category (gaps b)) mode B p
    (fun b hb => (stable b hb).1) (fun b _ => congrArg category (period b))
  let a := B + p*i
  let c := B + p*l
  have phase (n d : ℕ) : gaps (B+p*n+d) = gaps (B+d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, show B+(p*n+p)+d = (B+p*n+d)+p by omega]
      exact (period _).trans ih
  have same (d : ℕ) : gaps (a+d) = gaps (c+d) := (phase i d).trans (phase l d).symm
  have cuts : StrictMono (cut gaps) := by
    apply strictMono_nat_of_lt_succ
    intro b
    change cut gaps b < cut gaps b + (6 + gaps b)
    omega
  have ac : a < c := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hil hp) B
  let T := N + cut gaps a
  let U := N + cut gaps c
  have ages : T < U := Nat.add_lt_add_left (cuts ac) N
  have both (k : ℕ) :
      Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k) ∧
      (Rule30.centerColumn (T+k) || Rule30.state (T+k) 1) =
        (Rule30.centerColumn (U+k) || Rule30.state (U+k) 1) := by
    obtain ⟨d, j, hj, ha, hc⟩ := aligned_ticks gaps a c same k
    have hj' : j < 6 + gaps (c+d) := (same d) ▸ hj
    have ht : T+k = N + cut gaps (a+d) + j := by dsimp only [T]; omega
    have hu : U+k = N + cut gaps (c+d) + j := by dsimp only [U]; omega
    rw [ht, hu]
    refine ⟨(wall _ _ hj).trans (wall _ _ hj').symm, ?_⟩
    have left := (stable (a+d) (by dsimp [a]; omega)).2 j hj
    have right := (stable (c+d) (by dsimp [c]; omega)).2 j hj'
    have eqMode : mode (a+d) = mode (c+d) := modes d
    rw [eqMode] at left
    exact left.trans right.symm
  obtain ⟨k, bad⟩ := W51.MixedClock.masked_distinguishes T U ages (fun k => (both k).1)
  exact bad (both k).2

end W51.RankedMixture
