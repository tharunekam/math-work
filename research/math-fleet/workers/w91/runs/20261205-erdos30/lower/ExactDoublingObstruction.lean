import CanonicalLindstrom
import PrimePowerEmptyArc

/-! The Sidon maximum at square lengths has arbitrarily late strict doubling drops. -/

namespace W91.ExactDoublingObstruction

noncomputable abbrev squareSize (n : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 (n^2))

private theorem iterate_doubling {m d : ℕ}
    (h : ∀ j < d, 2 * squareSize (2^j*m) ≤ squareSize (2*(2^j*m))) :
    ∀ j ≤ d, 2^j * squareSize m ≤ squareSize (2^j*m) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hprev := Nat.mul_le_mul_left 2 (ih (by omega))
    have hnext := h j (by omega)
    have hre (x : ℕ) : 2^(j+1)*x = 2*(2^j*x) := by rw [pow_succ]; ring
    rw [hre (squareSize m), hre m]
    exact hprev.trans hnext

private theorem endpoint_upper (q : ℕ) (hq : 2 < q) :
    squareSize (2*q*(q-1)) < 2*q*q := by
  let n := 2*q*(q-1)
  have hn : n + 2*q = 2*q*q := by
    calc
      n + 2*q = 2*q*((q-1)+1) := by dsimp [n]; ring
      _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ q by omega)]
  have hn' : (n:ℝ) + ((2*q:ℕ):ℝ) = ((2*q*q:ℕ):ℝ) := by exact_mod_cast hn
  have hsize : n ≤ 2*q*q := Nat.mul_le_mul_left _ (Nat.sub_le q 1)
  have hsize' : (n:ℝ) ≤ 2*(q:ℝ)*(q:ℝ) := by exact_mod_cast hsize
  have hsq : (n:ℝ) ≤ (3*(q:ℝ)/2)^2 := by nlinarith [sq_nonneg (q:ℝ)]
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (show 0 ≤ 3*(q:ℝ)/2 by positivity)] at hs
  have hq' : (2:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hgap : 3*(q:ℝ)/2+1 < ((2*q:ℕ):ℝ) := by push_cast; linarith
  have hupper : (squareSize n:ℝ) ≤ (n:ℝ)+Real.sqrt (n:ℝ)+1 :=
    W91.CanonicalLindstrom.square_upper n
  have hend : (squareSize n:ℝ) < ((2*q*q:ℕ):ℝ) := by linarith
  exact_mod_cast hend

/-- A strict drop occurs at one of the first a+1 dyadic multiples of 2^a−1. -/
theorem drop_on_dyadic_block (a : ℕ) (ha : 2 ≤ a) :
    ∃ j < a+1, squareSize (2*(2^j*(2^a-1))) < 2*squareSize (2^j*(2^a-1)) := by
  let q := 2^a
  have hq : 2 < q := by
    have hp : (2:ℕ)^2 ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    change 2 < 2^a
    omega
  have hbase : q ≤ squareSize (q-1) :=
    W38.PrimePowerEmptyArc.prime_power_square_predecessor 2 a Nat.prime_two (by omega) hq
  change ∃ j < a+1, squareSize (2*(2^j*(q-1))) < 2*squareSize (2^j*(q-1))
  by_contra! h
  have hlong := iterate_doubling (m := q-1) (d := a+1) h (a+1) le_rfl
  have hpow : (2:ℕ)^(a+1)=2*q := by rw [pow_succ]; exact Nat.mul_comm _ _
  rw [hpow] at hlong
  exact (not_le_of_gt (endpoint_upper q hq)) ((Nat.mul_le_mul_left (2*q) hbase).trans hlong)

/-- The bounded witness lies between m and m(m+1) for m one below a dyadic prime power. -/
theorem drop_between_predecessor_and_product (a : ℕ) (ha : 2 ≤ a) :
    ∃ m, 2^a-1 ≤ m ∧ m ≤ 2^a*(2^a-1) ∧ 2*squareSize m > squareSize (2*m) := by
  obtain ⟨j, hj, h⟩ := drop_on_dyadic_block a ha
  refine ⟨2^j*(2^a-1), ?_, ?_, h⟩
  · calc
      2^a-1 = 1*(2^a-1) := by simp
      _ ≤ 2^j*(2^a-1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (show 0 < (2:ℕ)^j by positivity))
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- In particular, exact doubling cannot persist beyond any threshold. -/
theorem arbitrarily_late_strict_doubling_drop (K : ℕ) :
    ∃ m ≥ K, 2*squareSize m > squareSize (2*m) := by
  let a := K+2
  obtain ⟨m, hm, _, h⟩ := drop_between_predecessor_and_product a (by dsimp [a]; omega)
  refine ⟨m, ?_, h⟩
  have hp : a < 2^a := Nat.lt_two_pow_self
  have hK : K ≤ 2^a-1 := by dsimp [a] at hp ⊢; omega
  exact hK.trans hm

/-- Even a parameter-dependent threshold cannot make unweakened doubling eventual. -/
theorem not_eventual_exact_doubling :
    ¬ (∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      2 * (squareSize m : ℝ) ≤ (squareSize (2*m) : ℝ)) := by
  intro h
  obtain ⟨K, hK⟩ := h 1 (by norm_num)
  obtain ⟨m, hm, hdrop⟩ := arbitrarily_late_strict_doubling_drop K
  have hweak : 2*squareSize m ≤ squareSize (2*m) := by exact_mod_cast hK m hm
  exact (not_le_of_gt hdrop) hweak

/-- The first block already confines a strict drop to three explicit square roots. -/
theorem drop_on_first_block :
    ∃ m ∈ ({3,6,12} : Finset ℕ), 2*squareSize m > squareSize (2*m) := by
  obtain ⟨j, hj, h⟩ := drop_on_dyadic_block 2 (by decide)
  refine ⟨2^j*(2^2-1), ?_, h⟩
  interval_cases j <;> decide

end W91.ExactDoublingObstruction
