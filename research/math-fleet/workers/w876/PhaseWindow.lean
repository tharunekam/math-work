import SeparatedGluing

/-!
# Additive phases for separating old and new Sidon marks

An interval of phases separates the sums when old marks have phase at most X
and new marks have phase in [lo,hi].  The phase may wrap many times inside
the integer block.
-/

namespace SidonGluing

theorem separated_pair_residues {q X lo hi a b u v : Nat}
    (small : X + hi < q) (lower : X + hi < lo + lo) (upper : hi + hi < q + lo)
    (ha : a ≤ X) (hb : lo ≤ b ∧ b ≤ hi) (hu : lo ≤ u ∧ u ≤ hi)
    (hv : lo ≤ v ∧ v ≤ hi) : (a + b) % q ≠ (u + v) % q := by
  intro h
  rw [Nat.mod_eq_of_lt (by omega : a + b < q)] at h
  by_cases hsum : u + v < q
  · rw [Nat.mod_eq_of_lt hsum] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ u + v),
        Nat.mod_eq_of_lt (by omega : u + v - q < q)] at h
    omega

/-- The additive circle character n ↦ c*n modulo q, using integer residues. -/
def scaledPhase (q c n : Nat) : Nat := (c * n) % q

theorem scaledPhase_add (q c a b : Nat) :
    (scaledPhase q c a + scaledPhase q c b) % q = scaledPhase q c (a + b) := by
  unfold scaledPhase
  rw [Nat.mul_add, Nat.add_mod (c*a) (c*b) q]

theorem sidon_union_of_phase (O B : Nat → Prop) (old : Sidon O) (newBlock : Sidon B)
    (gap : ∀ a b u, O a → O b → B u → a + b < u)
    (differences : ∀ a b u v, O a → O b → B u → B v → b < a → v < u →
      a - b ≠ u - v)
    (phase : Nat → Nat) (q X lo hi : Nat)
    (additive : ∀ a b, (phase a + phase b) % q = phase (a + b))
    (old_phase : ∀ a, O a → phase a ≤ X)
    (new_phase : ∀ a, B a → lo ≤ phase a ∧ phase a ≤ hi)
    (small : X + hi < q) (lower : X + hi < lo + lo) (upper : hi + hi < q + lo) :
    Sidon (fun n => O n ∨ B n) := by
  apply sidon_union O B old newBlock gap differences
  intro a b u v ha hb hu hv hsum
  apply separated_pair_residues small lower upper (old_phase a ha)
    (new_phase b hb) (new_phase u hu) (new_phase v hv)
  rw [additive, additive, hsum]

end SidonGluing
