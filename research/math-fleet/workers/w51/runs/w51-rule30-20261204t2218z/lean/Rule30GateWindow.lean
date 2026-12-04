import FormalConjectures.Other.Rule30

/-! A local obstruction to a repeated center block. The upstream research
theorem is not used. The two observed columns are the actual singleton
Rule 30 orbit, at sites one and two to the right of the center. -/

namespace W51.Rule30Gates

def eastOne (s : ℕ) : Bool := Rule30.state s 1

def eastTwo (s : ℕ) : Bool := Rule30.state s 2

def Gate (s : ℕ) : Prop := eastOne s = false ∧ eastTwo s = true

private theorem xor_two_copies (c a b : Bool) :
    xor (xor c a) (xor c b) = xor a b := by
  cases c <;> cases a <;> cases b <;> rfl

private theorem xor_cross (a b d : Bool)
    (h : xor d b = xor b a) : d = a := by
  cases a <;> cases b <;> cases d <;> first | rfl | cases h

private theorem or_eq_of_no_gate (a b : Bool) (h : ¬ (a = false ∧ b = true)) :
    (a || b) = a := by
  cases a <;> cases b <;> simp_all

theorem step_of_no_gate (s : ℕ) (h : ¬ Gate s) :
    eastOne (s + 1) = xor (Rule30.centerColumn s) (eastOne s) := by
  change xor (Rule30.state s 0) (eastOne s || eastTwo s) = _
  exact congrArg (xor (Rule30.state s 0)) (or_eq_of_no_gate _ _ h)

/-- Under a repeated center block and no effective gates, the XOR of
the two corresponding eastern bits is independent of the phase. -/
theorem constant_phase_difference (t p : ℕ)
    (hblock : ∀ j < p, Rule30.centerColumn (t + j + p) = Rule30.centerColumn (t + j))
    (hnone : ∀ j < p + p, ¬ Gate (t + j)) :
    ∀ j ≤ p, xor (eastOne (t + j + p)) (eastOne (t + j)) =
      xor (eastOne (t + p)) (eastOne t) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hjp : j < p := by omega
    have left : ¬ Gate (t + j) := hnone j (by omega)
    have right : ¬ Gate (t + j + p) := by
      rw [Nat.add_assoc]
      exact hnone (j + p) (by omega)
    change xor (eastOne (t + (j + 1) + p)) (eastOne (t + (j + 1))) = _
    rw [show t + (j + 1) + p = (t + j + p) + 1 by omega,
        show t + (j + 1) = (t + j) + 1 by omega,
        step_of_no_gate _ right, step_of_no_gate _ left,
        hblock j hjp, xor_two_copies]
    exact ih (by omega)

/-- If the same center word occurs in two adjacent p-blocks and the first
eastern bit differs at the block endpoints two periods apart, some site-1
white cell in their union must have had a black neighbor at site 2. -/
theorem gate_of_two_block_discrepancy (t p : ℕ)
    (hblock : ∀ j < p, Rule30.centerColumn (t + j + p) = Rule30.centerColumn (t + j))
    (hne : eastOne (t + p + p) ≠ eastOne t) :
    ∃ j < p + p, Gate (t + j) := by
  classical
  by_contra h
  have hn : ∀ j < p + p, ¬ Gate (t + j) := fun j hj hg => h ⟨j, hj, hg⟩
  have eq := constant_phase_difference t p hblock hn p (Nat.le_refl p)
  exact hne (xor_cross _ _ _ eq)

#print axioms gate_of_two_block_discrepancy

end W51.Rule30Gates
