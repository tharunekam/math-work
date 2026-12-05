import Rule30GapTransfer
import Rule30GapTables

/-! # Periodic mixtures of `101011` with gaps of at least seven white ticks

At each block start the physical eight-cell eastern window supplies a mode
and a rank. The potential for that mode decreases weakly on every physical
tick. When the endpoint ranks agree, the finite certificate gives a legal
mode transition and guarantees that every masked observation in the block
agrees with the supplied reading.
-/

namespace W51.RankedMixture.Physical

private theorem first_site (t : ℕ) : (take8 t).one = Rule30.state t 1 := rfl

private def masked (t : ℕ) : Bool := Rule30.centerColumn t || (take8 t).one

/-- Whether any of the first `n` physical observations disagreed with the mode. -/
private def badFlag (m : Mode) (t : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => badFlag m t n || (masked (t+n) != visible m n)

private theorem clear_or : ∀ a x y : Bool, (a || (x != y)) = false →
    a = false ∧ x = y := by decide

private theorem readings_of_clear (m : Mode) (t n : ℕ) : badFlag m t n = false →
    ∀ j < n, masked (t+j) = visible m j := by
  induction n with
  | zero => intro _ j hj; omega
  | succ n ih =>
    intro clear j hj
    have pair := clear_or (badFlag m t n) (masked (t+n)) (visible m n) clear
    by_cases last : j = n
    · subst j
      exact pair.2
    · exact ih pair.1 j (by omega)

/-- The tick potential along the physical strip never exceeds its initial rank. -/
private theorem during (t L : ℕ)
    (wall : ∀ j < L, Rule30.centerColumn (t+j) = pulse j) (k : ℕ) (hk : k ≤ L) :
    pot (pos k) (modeOf (take8 t)) (badFlag (modeOf (take8 t)) t k) (take8 (t+k)) ≤
      value (take8 t) := by
  let m := modeOf (take8 t)
  change pot (pos k) m (badFlag m t k) (take8 (t+k)) ≤ value (take8 t)
  induction k with
  | zero => exact (start (take8 t)).le
  | succ k ih =>
    have wall_k := wall k (by omega)
    have at_next : take8 (t+(k+1)) =
        step8 (pulse k) (Rule30.state (t+k) 9) (take8 (t+k)) := by
      rw [show t+(k+1) = (t+k)+1 by omega, take8_succ, wall_k]
    have flag_next : badFlag m t (k+1) =
        (badFlag m t k || ((pulse k || (take8 (t+k)).one) != visible m k)) := by
      simp only [badFlag, masked, wall_k]
    rw [at_next, flag_next]
    exact (advance_tick k m (badFlag m t k) (take8 (t+k)) (Rule30.state (t+k) 9)).trans
      (ih (by omega))

private theorem whole_block (t q : ℕ) (hq : 7 ≤ q)
    (wall : ∀ j < 6 + q, Rule30.centerColumn (t+j) = pulse j) :
    value (take8 (t+(6+q))) ≤ value (take8 t) ∧
      (value (take8 (t+(6+q))) = value (take8 t) →
        nextMode (category q) (modeOf (take8 t)) (modeOf (take8 (t+(6+q)))) = true ∧
        ∀ j < 6 + q, masked (t+j) = visible (modeOf (take8 t)) j) := by
  let m := modeOf (take8 t)
  let L := 6+q
  have upper := during t L wall L (Nat.le_refl _)
  have lower := finish q hq m (badFlag m t L) (take8 (t+L))
  refine ⟨lower.1.trans upper, fun equal => ?_⟩
  have clear := lower.2 (Nat.le_antisymm lower.1 (upper.trans equal.ge))
  exact ⟨clear.2, readings_of_clear m t L clear.1⟩

/-- No singleton center tail repeats any periodic sequence of the core `101011`
with seven or more white ticks between consecutive copies. -/
theorem excludes_periodic_gaps (N p : ℕ) (gaps : ℕ → ℕ) (hp : 0 < p)
    (min_gap : ∀ b, 7 ≤ gaps b) (period : ∀ b, gaps (b+p) = gaps b) :
    ¬ follows N gaps := by
  let row (b : ℕ) := take8 (N + cut gaps b)
  apply excludes_of_certificate N p gaps (fun b => value (row b)) (fun b => modeOf (row b)) hp period
  intro wall b
  have block := whole_block (N + cut gaps b) (gaps b) (min_gap b) (wall b)
  have boundary : N + cut gaps (b+1) = (N + cut gaps b) + (6 + gaps b) := by
    change N + (cut gaps b + (6 + gaps b)) = (N + cut gaps b) + (6 + gaps b)
    omega
  simpa only [row, boundary, masked, first_site] using block

end W51.RankedMixture.Physical
