import RamseyTableCertificate
import Mathlib.Data.Nat.Choose.Basic

namespace Erdos77Mesoscopic

open SimpleGraph Erdos77Bounds

/-- The symmetry and monotonicity below apply to the actual Ramsey numbers. -/
theorem ramsey_mono {a b i j : ℕ} (ha : a ≤ i) (hb : b ≤ j) :
    classicalRamsey a b ≤ classicalRamsey i j := by
  by_contra! bad
  obtain ⟨G, red, blue⟩ := exists_ramseyFree_of_lt (k := a) (l := b) bad
  rcases classicalRamsey_property_of_card i j (by simp) G with r | s
  · exact r.not_cliqueFree (CliqueFree.mono ha red)
  · exact s.not_cliqueFree (CliqueFree.mono hb blue)

private theorem transpose_le (i j : ℕ) : classicalRamsey i j ≤ classicalRamsey j i := by
  by_contra! bad
  obtain ⟨G, red, blue⟩ := exists_ramseyFree_of_lt (k := i) (l := j) bad
  rcases classicalRamsey_property_of_card j i (by simp) Gᶜ with r | s
  · exact r.not_cliqueFree blue
  · exact s.not_cliqueFree (by simpa using red)

theorem ramsey_transpose (i j : ℕ) : classicalRamsey i j = classicalRamsey j i :=
  le_antisymm (transpose_le i j) (transpose_le j i)

private theorem pascal {i j : ℕ} (ip : 0 < i) (jp : 0 < j) :
    classicalRamsey (i+1) (j+1) ≤ classicalRamsey i (j+1) + classicalRamsey (i+1) j := by
  let P := classicalRamsey i (j+1)
  let Q := classicalRamsey (i+1) j
  have one : 1 ≤ classicalRamsey 1 1 := le_diagonalRamsey 1
  have pp : 1 ≤ P := one.trans (ramsey_mono (by omega) (by omega))
  have qp : 1 ≤ Q := one.trans (ramsey_mono (by omega) (by omega))
  exact Erdos77Table.le_of_degree_caps (i+1) (j+1) (P+Q) P Q (by omega) (by omega)
    (by omega) (by simp [P]) (by simpa [Q] using (ramsey_transpose j (i+1)).le) (by omega)

/-- Stop the Pascal recursion at the bottom or left boundary of a finite
rectangle. The common boundary bound is multiplied by its binomial coefficient. -/
theorem pascal_rectangle (F : ℕ → ℕ → ℕ) (a b B : ℕ)
    (row : ∀ x ≤ a, F x 0 ≤ B) (col : ∀ y ≤ b, F 0 y ≤ B)
    (step : ∀ x < a, ∀ y < b, F (x+1) (y+1) ≤ F x (y+1) + F (x+1) y) :
    F a b ≤ (a+b).choose a * B := by
  suffices h : ∀ x y, x ≤ a → y ≤ b → F x y ≤ (x+y).choose x * B from h a b le_rfl le_rfl
  intro x
  induction x with
  | zero =>
    intro y _ hy
    simpa using col y hy
  | succ x ih =>
    intro y
    induction y with
    | zero =>
      intro hx _
      simpa using row (x+1) hx
    | succ y inner =>
      intro hx hy
      have coeff : (x+1+(y+1)).choose (x+1) =
          (x+(y+1)).choose x + (x+1+y).choose (x+1) := by
        rw [show x+1+(y+1)=(x+y+1)+1 by omega, Nat.choose_succ_succ,
          show x+(y+1)=x+y+1 by omega, show x+1+y=x+y+1 by omega]
      rw [coeff, Nat.add_mul]
      exact (step x (by omega) y (by omega)).trans
        (Nat.add_le_add (ih (y+1) (by omega) hy) (inner hx (by omega)))

/-- Bound the off-diagonal strip at its actual diagonal boundary. -/
theorem mixed_strip (n d : ℕ) :
    classicalRamsey (n+1) (n+1+d) ≤ (n+d).choose n * diagonalRamsey (n+1) := by
  apply pascal_rectangle (fun x y => classicalRamsey (x+1) (n+1+y)) n d
  · intro x hx
    exact ramsey_mono (by omega) le_rfl
  · intro y _
    exact (Erdos77Certificate.classicalRamsey_one_le _).trans
      ((show 1 ≤ n+1 by omega).trans (le_diagonalRamsey (n+1)))
  · intro x _ y _
    exact pascal (by omega) (by omega)

/-- A two-scale comparison between actual diagonal Ramsey numbers. The
binomial factor depends on the distance between the two scales. -/
theorem diagonal_binomial_modulus (n d : ℕ) :
    diagonalRamsey (n+1+d) ≤ (d+d).choose d * ((n+d).choose n * diagonalRamsey (n+1)) := by
  have h := pascal_rectangle (fun x y => classicalRamsey (n+1+x) (n+1+y)) d d
    (classicalRamsey (n+1) (n+1+d))
    (fun x hx => by simp only [Nat.add_zero]; rw [ramsey_transpose]; exact ramsey_mono le_rfl (by omega))
    (fun y hy => by simp only [Nat.add_zero]; exact ramsey_mono le_rfl (by omega))
    (fun x _ y _ => pascal (by omega) (by omega))
  exact h.trans (Nat.mul_le_mul_left _ (mixed_strip n d))

end Erdos77Mesoscopic

#print axioms Erdos77Mesoscopic.ramsey_mono
#print axioms Erdos77Mesoscopic.ramsey_transpose
#print axioms Erdos77Mesoscopic.pascal_rectangle
#print axioms Erdos77Mesoscopic.mixed_strip
#print axioms Erdos77Mesoscopic.diagonal_binomial_modulus
