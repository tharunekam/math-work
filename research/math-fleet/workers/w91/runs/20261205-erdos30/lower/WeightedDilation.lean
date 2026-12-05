import ExactDoublingObstruction

/-! A large Sidon ruler at one square forces a large loss under every integer
dilation. The argument uses the Lindström upper bound at a later square. -/

namespace W91.WeightedDilation

open W91.ExactDoublingObstruction

private theorem upper_of_le_square {n z : ℕ} (h : n ≤ z^2) :
    squareSize n ≤ n + z + 1 := by
  have hc : (n : ℝ) ≤ (z : ℝ)^2 := by exact_mod_cast h
  have hr : Real.sqrt (n : ℝ) ≤ (z : ℝ) := by
    calc
      _ ≤ Real.sqrt ((z : ℝ)^2) := Real.sqrt_le_sqrt hc
      _ = _ := Real.sqrt_sq (Nat.cast_nonneg z)
  have hu := W91.CanonicalLindstrom.square_upper n
  change (squareSize n : ℝ) ≤ (n : ℝ) + Real.sqrt (n : ℝ) + 1 at hu
  have hn : (squareSize n : ℝ) ≤ (n : ℝ) + z + 1 := by linarith
  exact_mod_cast hn

private theorem advance {b s u v w : ℕ} (hb : 2 ≤ b) (hu : u+s ≤ v)
    (hstep : b*v < w+(b-1)*s) : b*u+s < w := by
  have factor : b*s = (b-1)*s+s := by
    calc
      b*s = (b-1+1)*s := congrArg (fun k : ℕ => k*s) (by omega)
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have scaled := Nat.mul_le_mul_left b hu
  rw [Nat.mul_add, factor] at scaled
  omega

/-- The sum of the first t powers of b, computed by Horner's rule. -/
def geometricSum (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => b*geometricSum b t+1

private theorem power_le_sum (b : ℕ) (t : ℕ) : b^t ≤ geometricSum b (t+1) := by
  induction t with
  | zero => simp [geometricSum]
  | succ t ih =>
    change b^(t+1) ≤ b*geometricSum b (t+1)+1
    rw [pow_succ, Nat.mul_comm (b^t) b]
    have h := Nat.mul_le_mul_left b ih
    omega

/-- If all t comparisons lost fewer than (b−1)s marks, their accumulated
one-mark improvements would exceed the square-root error at the last scale. -/
theorem loss_of_horizon (b m s t z : ℕ) (hb : 2 ≤ b) (hseed : m+s ≤ squareSize m)
    (hcap : b^t*m ≤ z^2) (hgap : z+1 < s+geometricSum b t) :
    ∃ j < t, squareSize (b^(j+1)*m)+(b-1)*s ≤ b*squareSize (b^j*m) := by
  by_contra! hall
  let f := fun j : ℕ => squareSize (b^j*m)
  have step (j : ℕ) (hj : j < t) : b*f j < f (j+1)+(b-1)*s := hall j hj
  have growth : ∀ j ≤ t, b^j*m+geometricSum b j+s ≤ f j := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [f, pow_zero, one_mul, geometricSum, Nat.add_zero] using hseed
    | succ j ih =>
      intro hj
      have lift := advance hb (ih (by omega)) (step j (by omega))
      have mult : b*(b^j*m+geometricSum b j) = b^(j+1)*m+b*geometricSum b j := by
        rw [pow_succ]
        ring
      rw [mult] at lift
      change b^(j+1)*m+(b*geometricSum b j+1)+s ≤ f (j+1)
      omega
  have last := growth t le_rfl
  change b^t*m+geometricSum b t+s ≤ squareSize (b^t*m) at last
  have upper := upper_of_le_square hcap
  omega

/-- For every integer dilation b and seed m with surplus s, some adjacent
dilation loses at least (b−1)s marks. If m ≤ bᵃ, a+2 comparisons suffice. -/
theorem loss_from_surplus (b m s a : ℕ) (hb : 2 ≤ b) (hs : 1 ≤ s)
    (hm : m ≤ b^a) (hseed : m+s ≤ squareSize m) :
    ∃ j < a+2, squareSize (b^(j+1)*m)+(b-1)*s ≤ b*squareSize (b^j*m) := by
  apply loss_of_horizon b m s (a+2) (b^(a+1)) hb hseed
  · calc
      b^(a+2)*m ≤ b^(a+2)*b^a := Nat.mul_le_mul_left _ hm
      _ = _ := by rw [pow_succ b (a+1), pow_succ b a, pow_two]; ring
  · have h := Nat.mul_le_mul_left b (power_le_sum b a)
    change b^(a+1)+1 < s+(b*geometricSum b (a+1)+1)
    rw [pow_succ, Nat.mul_comm (b^a) b]
    omega

end W91.WeightedDilation
