module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

@[expose] public section

namespace Erdos711.TwoPositionGrid

variable {R ι : Type*} [CommRing R] [IsDomain R] [DecidableEq R]

/-- An injective family of zeros on a square grid has at most degree times side length points. -/
theorem card_le_of_grid_zeros (D : Finset ι) (A : Finset R)
    (P : MvPolynomial (Fin 2) R) (hP : P ≠ 0)
    (point : ι → Fin 2 → R) (hinj : Set.InjOn point (D : Set ι))
    (hmem : ∀ d ∈ D, ∀ i, point d i ∈ A)
    (hzero : ∀ d ∈ D, MvPolynomial.eval (point d) P = 0) :
    D.card ≤ P.totalDegree * A.card := by
  classical
  obtain hD | ⟨d₀, hd₀⟩ := D.eq_empty_or_nonempty
  · simp [hD]
  have hA : 0 < A.card := Finset.card_pos.mpr ⟨point d₀ 0, hmem d₀ hd₀ 0⟩
  have ha : (0 : ℚ≥0) < A.card := by exact_mod_cast hA
  let zeros : Finset (Fin 2 → R) :=
    (Fintype.piFinset (fun _ : Fin 2 => A)).filter (fun q => MvPolynomial.eval q P = 0)
  have hcount : D.card ≤ zeros.card := by
    apply Finset.card_le_card_of_injOn point _ hinj
    intro d hd
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hmem d hd), hzero d hd⟩
  have hb : (zeros.card : ℚ≥0) / (A.card : ℚ≥0) ^ 2 ≤
      (P.totalDegree : ℚ≥0) / A.card :=
    MvPolynomial.schwartz_zippel_totalDegree hP A
  have hc := (div_le_div_iff₀ (pow_pos ha 2) ha).mp hb
  rw [pow_two, ← mul_assoc] at hc
  have hbound : zeros.card ≤ P.totalDegree * A.card := by
    exact_mod_cast le_of_mul_le_mul_right hc ha
  exact hcount.trans hbound

/-- The first two positions of the progression starting at `x` with difference `d`. -/
def adjacentPair (x d : R) (i : Fin 2) : R := if i = 0 then x else x + d

/-- Both coordinates determine the direction, even when distinct directions start together. -/
theorem adjacentPair_injective (start : R → R) :
    Function.Injective (fun d => adjacentPair (start d) d) := by
  intro d e h
  have hx : start d = start e := by simpa [adjacentPair] using congrFun h 0
  have hy : start d + d = start e + e := by
    simpa [adjacentPair] using congrFun h 1
  rw [hx] at hy
  exact add_left_cancel hy

/-- A nonzero bivariate polynomial in the paired coordinates bounds the number of
directions whose chosen adjacent positions belong to the grid and annihilate it. -/
theorem card_directions_le (D A : Finset R) (start : R → R)
    (P : MvPolynomial (Fin 2) R) (hP : P ≠ 0)
    (hfirst : ∀ d ∈ D, start d ∈ A) (hnext : ∀ d ∈ D, start d + d ∈ A)
    (hzero : ∀ d ∈ D, MvPolynomial.eval (adjacentPair (start d) d) P = 0) :
    D.card ≤ P.totalDegree * A.card := by
  apply card_le_of_grid_zeros D A P hP _ (adjacentPair_injective start).injOn _ hzero
  intro d hd i
  by_cases hi : i = 0
  · simpa [adjacentPair, hi] using hfirst d hd
  · simpa [adjacentPair, hi] using hnext d hd

end Erdos711.TwoPositionGrid

#print axioms Erdos711.TwoPositionGrid.card_le_of_grid_zeros
#print axioms Erdos711.TwoPositionGrid.adjacentPair_injective
#print axioms Erdos711.TwoPositionGrid.card_directions_le
