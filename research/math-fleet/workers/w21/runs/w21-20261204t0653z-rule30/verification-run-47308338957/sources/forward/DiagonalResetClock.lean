import W21Rule30.SeedSupport

/-!
# Reset and period doubling along the singleton's moving left diagonals

The left-diagonal reset, the exclusion of consecutive white tails, and the
black tail two positions after a white one are established results of
Rule30PrizeKit. See Rule30LeftReset, Rule30LeftUnbounded, and
Rule30ClockNearSquares at commit 9cf48d591785a51168f591c763de379ae7bb22b6.
The proofs below work directly with the canonical singleton and Boolean
streams. The temporal argument compares a stream with its shift by P.
-/
namespace MathFleetW21Rule30.LeftDiagonal

def D (j t : ℕ) : Bool := Rule30.state t ((j : ℤ) - (t : ℤ))

def HasTailPeriod (z : ℕ → Bool) (P : ℕ) : Prop :=
  ∃ N : ℕ, ∀ t ≥ N, z (t+P) = z t

def HasTailValue (z : ℕ → Bool) (v : Bool) : Prop :=
  ∃ N : ℕ, ∀ t ≥ N, z t = v

private theorem later_black (b : ℕ → Bool) (hw : ¬ HasTailValue b false) (N : ℕ) :
    ∃ t ≥ N, b t = true := by
  by_contra h
  apply hw
  refine ⟨N, ?_⟩
  intro t ht
  cases e : b t with
  | false => rfl
  | true => exact False.elim (h ⟨t, ht, e⟩)

private theorem period_of_agreement {a b z : ℕ → Bool} {P N t : ℕ}
    (step : ∀ u, z (u+1) = xor (a u) (b u || z u))
    (ap : ∀ u ≥ N, a (u+P) = a u) (bp : ∀ u ≥ N, b (u+P) = b u)
    (ht : N ≤ t) (agree : z (t+P) = z t) : HasTailPeriod z P := by
  have walk : ∀ k : ℕ, z ((t+k)+P) = z (t+k) := by
    intro k
    induction k with
    | zero => exact agree
    | succ k ih =>
      rw [show (t+(k+1))+P = ((t+k)+P)+1 by omega,
        show t+(k+1) = (t+k)+1 by omega, step ((t+k)+P), step (t+k),
        ap (t+k) (by omega), bp (t+k) (by omega), ih]
  refine ⟨t, ?_⟩
  intro u hu
  have h := walk (u-t)
  rwa [show t+(u-t) = u by omega] at h

theorem tail_period_of_black_reset (a b z : ℕ → Bool) (P : ℕ)
    (step : ∀ t, z (t+1) = xor (a t) (b t || z t))
    (ha : HasTailPeriod a P) (hb : HasTailPeriod b P)
    (reset : ¬ HasTailValue b false) : HasTailPeriod z P := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  let N := max A B
  have ap : ∀ u ≥ N, a (u+P) = a u :=
    fun u hu => hA u ((Nat.le_max_left A B).trans hu)
  have bp : ∀ u ≥ N, b (u+P) = b u :=
    fun u hu => hB u ((Nat.le_max_right A B).trans hu)
  obtain ⟨t, ht, black⟩ := later_black b reset N
  have agree : z ((t+1)+P) = z (t+1) := by
    rw [show (t+1)+P = (t+P)+1 by omega, step (t+P), step t,
      ap t ht, bp t ht, black] <;> rfl
  exact period_of_agreement step ap bp (by omega) agree

private theorem equal_after_two_flips (a b c : Bool) (h1 : b ≠ a) (h2 : c ≠ b) :
    c = a := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem tail_period_double (a b z : ℕ → Bool) (P : ℕ)
    (step : ∀ t, z (t+1) = xor (a t) (b t || z t))
    (ha : HasTailPeriod a P) (hb : HasTailPeriod b P) : HasTailPeriod z (2*P) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  let N := max A B
  have ap : ∀ u ≥ N, a (u+P) = a u :=
    fun u hu => hA u ((Nat.le_max_left A B).trans hu)
  have bp : ∀ u ≥ N, b (u+P) = b u :=
    fun u hu => hB u ((Nat.le_max_right A B).trans hu)
  by_cases hit : ∃ t ≥ N, z (t+P) = z t
  · obtain ⟨u, hu, he⟩ := hit
    obtain ⟨U, period⟩ := period_of_agreement step ap bp hu he
    refine ⟨U, ?_⟩
    intro t ht
    rw [show t+2*P = (t+P)+P by omega, period (t+P) (by omega), period t ht]
  · refine ⟨N, ?_⟩
    intro t ht
    rw [show t+2*P = (t+P)+P by omega]
    apply equal_after_two_flips (z t) (z (t+P))
    · exact fun e => hit ⟨t, ht, e⟩
    · exact fun e => hit ⟨t+P, by omega, e⟩

theorem D_step (j t : ℕ) :
    D (j+2) (t+1) = xor (D j t) (D (j+1) t || D (j+2) t) := by
  unfold D
  rw [Rule30.state_succ]
  unfold Rule30.step
  have hl : ((j+2 : ℕ) : ℤ) - ((t+1 : ℕ) : ℤ) - 1 = (j : ℤ) - (t : ℤ) := by omega
  have hc : ((j+2 : ℕ) : ℤ) - ((t+1 : ℕ) : ℤ) = ((j+1 : ℕ) : ℤ) - (t : ℤ) := by omega
  have hr : ((j+2 : ℕ) : ℤ) - ((t+1 : ℕ) : ℤ) + 1 = ((j+2 : ℕ) : ℤ) - (t : ℤ) := by omega
  rw [hl, hr, hc]

theorem D_zero_black (t : ℕ) : D 0 t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Rule30.state (t+1) (0 - ((t+1 : ℕ) : ℤ)) = true
    rw [Rule30.state_succ]
    unfold Rule30.step
    have hl : Rule30.state t (0 - ((t+1 : ℕ) : ℤ) - 1) = false :=
      MathFleetW21Rule30.state_eq_false_of_lt_neg_time _ _ (by omega)
    have hc : Rule30.state t (0 - ((t+1 : ℕ) : ℤ)) = false :=
      MathFleetW21Rule30.state_eq_false_of_lt_neg_time _ _ (by omega)
    have hr : Rule30.state t (0 - ((t+1 : ℕ) : ℤ) + 1) = true := by
      rw [show (0 : ℤ) - ((t+1 : ℕ) : ℤ) + 1 = 0 - (t : ℤ) by omega]
      exact ih
    rw [hl, hc, hr] <;> rfl

theorem D_one_succ_black (t : ℕ) : D 1 (t+1) = true := by
  change Rule30.state (t+1) (1 - ((t+1 : ℕ) : ℤ)) = true
  rw [Rule30.state_succ]
  unfold Rule30.step
  have hl : Rule30.state t (1 - ((t+1 : ℕ) : ℤ) - 1) = false :=
    MathFleetW21Rule30.state_eq_false_of_lt_neg_time _ _ (by omega)
  have hc : Rule30.state t (1 - ((t+1 : ℕ) : ℤ)) = true := by
    rw [show (1 : ℤ) - ((t+1 : ℕ) : ℤ) = 0 - (t : ℤ) by omega]
    exact D_zero_black t
  rw [hl, hc] <;> rfl

theorem D_zero_period (P : ℕ) : HasTailPeriod (D 0) P :=
  ⟨0, fun t _ => (D_zero_black (t+P)).trans (D_zero_black t).symm⟩

theorem D_one_period (P : ℕ) : HasTailPeriod (D 1) P := by
  have black (t : ℕ) (ht : 1 ≤ t) : D 1 t = true := by
    cases t with
    | zero => omega
    | succ u => exact D_one_succ_black u
  exact ⟨1, fun t ht => (black (t+P) (by omega)).trans (black t ht).symm⟩

theorem no_two_white (j : ℕ) :
    ¬ (HasTailValue (D j) false ∧ HasTailValue (D (j+1)) false) := by
  induction j with
  | zero =>
    rintro ⟨⟨N, white⟩, _⟩
    have e := white N (le_refl N)
    rw [D_zero_black] at e
    cases e
  | succ j ih =>
    rintro ⟨white1, white2⟩
    apply ih
    refine ⟨?_, white1⟩
    obtain ⟨N1, h1⟩ := white1
    obtain ⟨N2, h2⟩ := white2
    refine ⟨max N1 N2, ?_⟩
    intro t ht
    have ht1 := (Nat.le_max_left N1 N2).trans ht
    have ht2 := (Nat.le_max_right N1 N2).trans ht
    have e := D_step j t
    rw [h2 (t+1) (by omega), h1 t ht1, h2 t ht2] at e
    simpa using e.symm

theorem black_two_after_white (j : ℕ) (white : HasTailValue (D j) false) :
    HasTailValue (D (j+2)) true := by
  have recurring : ¬ HasTailValue (D (j+1)) false :=
    fun h => no_two_white j ⟨white, h⟩
  obtain ⟨N, ha⟩ := white
  obtain ⟨t, ht, hb⟩ := later_black (D (j+1)) recurring N
  have first : D (j+2) (t+1) = true := by
    rw [D_step, ha t ht, hb] <;> rfl
  have walk : ∀ k : ℕ, D (j+2) (t+1+k) = true := by
    intro k
    induction k with
    | zero => exact first
    | succ k ih =>
      rw [show t+1+(k+1) = (t+1+k)+1 by omega, D_step,
        ha (t+1+k) (by omega), ih] <;> simp
  refine ⟨t+1, ?_⟩
  intro u hu
  have h := walk (u-(t+1))
  rwa [show t+1+(u-(t+1)) = u by omega] at h

end MathFleetW21Rule30.LeftDiagonal
