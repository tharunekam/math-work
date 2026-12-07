import BlockCanonical

/-! Product density for the primes, including the parity gain from all odd factors. -/

namespace Fleet687.Bonferroni

open Finset Nat

noncomputable def fullPrimeDensity (n : ℕ) : ℝ := ∏ p ∈ primesLE n, (1-(p : ℝ)⁻¹)

theorem full_density_nonneg (n : ℕ) : 0 ≤ fullPrimeDensity n := by
  unfold fullPrimeDensity
  exact prod_nonneg fun p _ => sub_nonneg.mpr (reciprocal_unit_interval p).2

private theorem full_density_step (n : ℕ) :
    fullPrimeDensity (n+1) = fullPrimeDensity n *
      (if (n+1).Prime then 1-((n+1 : ℕ) : ℝ)⁻¹ else 1) := by
  by_cases prime : (n+1).Prime
  · have add_prime : primesLE (n+1) = insert (n+1) (primesLE n) := by
      ext p
      constructor
      · intro member
        rcases mem_primesLE.mp member with ⟨small, good⟩
        by_cases last : p=n+1
        · exact mem_insert.mpr (Or.inl last)
        · exact mem_insert.mpr (Or.inr (mem_primesLE.mpr ⟨by omega, good⟩))
      · intro member
        rcases mem_insert.mp member with last | old
        · subst p
          exact mem_primesLE.mpr ⟨by omega, prime⟩
        · rcases mem_primesLE.mp old with ⟨small, good⟩
          exact mem_primesLE.mpr ⟨by omega, good⟩
    have fresh : n+1 ∉ primesLE n := by
      intro member
      have bound := (mem_primesLE.mp member).1
      omega
    simp only [fullPrimeDensity, add_prime, prod_insert fresh, if_pos prime]
    exact mul_comm ..
  · have same : primesLE (n+1) = primesLE n := by
      ext p
      constructor
      · intro member
        rcases mem_primesLE.mp member with ⟨small, good⟩
        have different : p ≠ n+1 := by
          intro eqn
          exact prime (eqn ▸ good)
        exact mem_primesLE.mpr ⟨by omega, good⟩
      · intro member
        rcases mem_primesLE.mp member with ⟨small, good⟩
        exact mem_primesLE.mpr ⟨by omega, good⟩
    simp only [fullPrimeDensity, same, if_neg prime, mul_one]

private theorem full_density_decreases (n : ℕ) :
    fullPrimeDensity (n+1) ≤ fullPrimeDensity n := by
  rw [full_density_step]
  split
  · have nonneg := (reciprocal_unit_interval (n+1)).1
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-((n+1 : ℕ) : ℝ)⁻¹ ≤ 1)
      (full_density_nonneg n)).trans_eq (mul_one _)
  · simp

private theorem odd_factor_square {a : ℝ} (ha : 0 < a) :
    a-2 ≤ a*(1-a⁻¹)^2 := by
  have identity : a*(1-a⁻¹)^2 = a-2+a⁻¹ := by
    field_simp [ha.ne']
    ring
  rw [identity]
  linarith only [inv_nonneg.mpr ha.le]

private theorem density_at_even_endpoint (m : ℕ) :
    1 ≤ 4*((2*m+1 : ℕ) : ℝ)*(fullPrimeDensity (2*m+2))^2 := by
  induction m with
  | zero =>
    have primes_two : primesLE 2 = ({2} : Finset ℕ) := by decide
    norm_num [fullPrimeDensity, primes_two]
  | succ m ih =>
    let a := 2*m+3
    let n := 2*m+2
    have ha : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by dsimp [a]; omega)
    have factor := sub_nonneg.mpr (reciprocal_unit_interval a).2
    have even_comp : ¬(a+1).Prime := by
      intro prime
      have divisor : 2 ∣ a+1 := ⟨m+2, by dsimp [a]; omega⟩
      rcases (Nat.dvd_prime prime).mp divisor with impossible | equal
      · omega
      · dsimp [a] at equal
        omega
    have after : fullPrimeDensity (a+1) = fullPrimeDensity a := by
      rw [full_density_step, if_neg even_comp, mul_one]
    have step : fullPrimeDensity n * (1-(a : ℝ)⁻¹) ≤ fullPrimeDensity a := by
      change fullPrimeDensity n * (1 - ((n+1 : ℕ) : ℝ)⁻¹) ≤ fullPrimeDensity (n+1)
      calc
        _ ≤ fullPrimeDensity n *
            (if (n+1).Prime then 1 - ((n+1 : ℕ) : ℝ)⁻¹ else 1) := by
          apply mul_le_mul_of_nonneg_left _ (full_density_nonneg n)
          split
          · exact le_rfl
          · have nonnegative := (reciprocal_unit_interval (n+1)).1
            linarith
        _ = fullPrimeDensity (n+1) := (full_density_step n).symm
    have numerator : ((2*m+1 : ℕ) : ℝ) = (a : ℝ)-2 := by
      dsimp [a]
      push_cast
      ring
    have bound := mul_le_mul_of_nonneg_right (odd_factor_square ha)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (fullPrimeDensity n)))
    have squared := pow_le_pow_left₀ (mul_nonneg (full_density_nonneg n) factor) step 2
    have last : 2*(m+1)+1=a := by dsimp [a]; omega
    have endpoint : 2*(m+1)+2=a+1 := by dsimp [a]; omega
    rw [last, endpoint, after]
    calc
      1 ≤ 4*((2*m+1 : ℕ) : ℝ)*(fullPrimeDensity n)^2 := ih
      _ ≤ 4*(a : ℝ)*(fullPrimeDensity n*(1-(a : ℝ)⁻¹))^2 := by
        rw [numerator]
        nlinarith only [bound]
      _ ≤ 4*(a : ℝ)*(fullPrimeDensity a)^2 :=
        mul_le_mul_of_nonneg_left squared (by positivity)

/-- The full prime density is at least the reciprocal square root of four times the cutoff. -/
theorem full_density_square (x : ℕ) (hx : 2 ≤ x) :
    1 ≤ 4*(x : ℝ)*(fullPrimeDensity x)^2 := by
  let m := (x-1)/2
  have low : 2*m+1 ≤ x := by dsimp [m]; omega
  have high : x ≤ 2*m+2 := by dsimp [m]; omega
  have endpoint : fullPrimeDensity (2*m+2) ≤ fullPrimeDensity x := by
    by_cases same : x=2*m+2
    · rw [same]
    · have odd : x=2*m+1 := by omega
      rw [odd]
      exact full_density_decreases (2*m+1)
  have low_cast : ((2*m+1 : ℕ) : ℝ) ≤ x := by exact_mod_cast low
  exact (density_at_even_endpoint m).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left low_cast (by norm_num))
      (pow_le_pow_left₀ (full_density_nonneg _) endpoint 2)
      (sq_nonneg _) (by positivity))

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.full_density_nonneg
#print axioms Fleet687.Bonferroni.full_density_square
