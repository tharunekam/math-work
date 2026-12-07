import RamseyTableCertificate
import Mathlib.Data.Nat.Choose.Sum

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

theorem pascal {i j : ℕ} (ip : 0 < i) (jp : 0 < j) :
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
    exact pascal (i:=x+1) (j:=n+1+y) (Nat.succ_pos x) (by omega)

/-- A two-scale comparison between actual diagonal Ramsey numbers. The
binomial factor depends on the distance between the two scales. -/
theorem diagonal_binomial_modulus (n d : ℕ) :
    diagonalRamsey (n+1+d) ≤ (d+d).choose d * ((n+d).choose n * diagonalRamsey (n+1)) := by
  have h := pascal_rectangle (fun x y => classicalRamsey (n+1+x) (n+1+y)) d d
    (classicalRamsey (n+1) (n+1+d))
    (fun x hx => by simp only [Nat.add_zero]; rw [ramsey_transpose]; exact ramsey_mono le_rfl (by omega))
    (fun y hy => by simp only [Nat.add_zero]; exact ramsey_mono le_rfl (by omega))
    (fun x _ y _ => pascal (i:=n+1+x) (j:=n+1+y) (by omega) (by omega))
  exact h.trans (Nat.mul_le_mul_left _ (mixed_strip n d))

/-- One summand of the natural-number binomial expansion. The tilt t is
free and can be selected after fixing the desired relative error. -/
theorem tilted_choose (n d t : ℕ) :
    t^n * (n+d).choose n ≤ (t+1)^(n+d) := by
  have term : t^n * 1^(n+d-n) * (n+d).choose n ≤
      ∑ i ∈ Finset.range (n+d+1), t^i * 1^(n+d-i) * (n+d).choose i :=
    Finset.single_le_sum (f := fun i : ℕ => t^i * 1^(n+d-i) * (n+d).choose i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have total : (∑ i ∈ Finset.range (n+d+1), t^i * 1^(n+d-i) * (n+d).choose i) = (t+1)^(n+d) := by
    simpa only [Nat.cast_id] using (add_pow t 1 (n+d)).symm
  rw [total] at term
  simpa only [one_pow, mul_one] using term

/-- An exact integer version of the relative-scale bound. Taking logs,
for positive t the difference of the unnormalized logarithms is at most
n·log(1+1/t) plus d·log(4(t+1)). -/
theorem diagonal_tilted_modulus (n d t : ℕ) :
    diagonalRamsey (n+1+d) * t^n ≤ 4^d * (t+1)^(n+d) * diagonalRamsey (n+1) := by
  have middle : (d+d).choose d ≤ 4^d := calc
    _ ≤ (2:ℕ)^(d+d) := by simpa using tilted_choose d d 1
    _ = 4^d := by rw [show d+d=2*d by omega, pow_mul]; rfl
  calc
    _ ≤ ((d+d).choose d * ((n+d).choose n * diagonalRamsey (n+1))) * t^n :=
      Nat.mul_le_mul_right _ (diagonal_binomial_modulus n d)
    _ = (d+d).choose d * (t^n * (n+d).choose n) * diagonalRamsey (n+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul middle (tilted_choose n d t))

end Erdos77Mesoscopic

#print axioms Erdos77Mesoscopic.ramsey_mono
#print axioms Erdos77Mesoscopic.ramsey_transpose
#print axioms Erdos77Mesoscopic.pascal_rectangle
#print axioms Erdos77Mesoscopic.mixed_strip
#print axioms Erdos77Mesoscopic.diagonal_binomial_modulus
#print axioms Erdos77Mesoscopic.tilted_choose
#print axioms Erdos77Mesoscopic.diagonal_tilted_modulus
