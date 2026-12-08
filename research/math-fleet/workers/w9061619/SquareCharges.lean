import HoleConservation

namespace PentominoSigned

/-- A consecutive row or column contains one excess even coordinate precisely
when its length is odd. -/
theorem alternating_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, paritySign j) = ((n % 2 : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases even : n % 2 = 0
    · have next : (n + 1) % 2 = 1 := by omega
      simp [paritySign, even, next]
    · have odd : n % 2 = 1 := by omega
      have next : (n + 1) % 2 = 0 := by omega
      simp [paritySign, even, odd, next]

private theorem residue_sum (n : ℕ) (k : Fin 3) (c : ℤ) :
    (∑ i ∈ Finset.range n, if i % 3 = k.val then c else 0) =
      (((n + 2 - k.val) / 3 : ℕ) : ℤ) * c := by
  have hk := k.isLt
  induction n with
  | zero =>
    have short : (0 + 2 - k.val) / 3 = 0 := by omega
    rw [short]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hit : n % 3 = k.val
    · have step : (n + 1 + 2 - k.val) / 3 = (n + 2 - k.val) / 3 + 1 := by omega
      rw [if_pos hit, step, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    · have step : (n + 1 + 2 - k.val) / 3 = (n + 2 - k.val) / 3 := by omega
      rw [if_neg hit, step, add_zero]

/-- Each complete block supplies one row of each residue. -/
def baseline (n : ℕ) (k : Fin 3) : ℤ :=
  (((n / 3 : ℕ) : ℤ) + if k.val < n % 3 then 1 else 0) * ((n % 2 : ℕ) : ℤ)

private theorem square_sum (n : ℕ) (k : Fin 3) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, rowWeight k (i,j)) = baseline n k := by
  have inner (i : ℕ) :
      (∑ j ∈ Finset.range n, rowWeight k (i,j)) =
        if i % 3 = k.val then ((n % 2 : ℕ) : ℤ) else 0 := by
    by_cases h : i % 3 = k.val <;> simp [rowWeight, h, alternating_sum]
  simp_rw [inner]
  rw [residue_sum]
  have hk := k.isLt
  by_cases short : k.val < n % 3
  · have eqn : (n + 2 - k.val) / 3 = n / 3 + 1 := by omega
    simp [baseline, short, eqn]
  · have eqn : (n + 2 - k.val) / 3 = n / 3 := by omega
    simp [baseline, short, eqn]

theorem square_row_weight (n : ℕ) (k : Fin 3) :
    weight (rowWeight k) (squareBoard n) = baseline n k := by
  unfold weight squareBoard
  rw [Finset.sum_product]
  exact square_sum n k

theorem square_col_weight (n : ℕ) (k : Fin 3) :
    weight (colWeight k) (squareBoard n) = baseline n k := by
  unfold weight squareBoard
  rw [Finset.sum_product, Finset.sum_comm]
  exact square_sum n k

def excess (n : ℕ) (r : Fin 3) : ℤ :=
  if r.val < n % 3 then ((n % 2 : ℕ) : ℤ) else 0

/-- In the holes, the signed row profile and the signed column profile each
equal a uniform integer offset plus the contribution of the incomplete block. -/
theorem hole_profiles {n : ℕ} {F : Finset (Finset (ℕ × ℕ))}
    (pack : OMA.S_oeis_a214294.IsPacking n F) :
    ∃ kr kc : ℤ, ∀ r : Fin 3,
      weight (rowWeight r) (packingHoles n F) = kr + excess n r ∧
      weight (colWeight r) (packingHoles n F) = kc + excess n r := by
  obtain ⟨R,C,charges⟩ := signed_residue_defects pack
  let core : ℤ := ((n / 3 : ℕ) : ℤ) * ((n % 2 : ℕ) : ℤ)
  refine ⟨core - R, core - C, ?_⟩
  intro r
  obtain ⟨row,col⟩ := charges r
  rw [square_row_weight] at row
  rw [square_col_weight] at col
  have split : baseline n r = core + excess n r := by
    by_cases lt : r.val < n % 3 <;> simp [baseline, core, excess, lt, add_mul]
  rw [split] at row col
  constructor <;> omega

#print axioms alternating_sum
#print axioms square_row_weight
#print axioms square_col_weight
#print axioms hole_profiles
end PentominoSigned
