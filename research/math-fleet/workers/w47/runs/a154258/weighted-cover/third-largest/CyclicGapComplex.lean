import CoverPeriodicity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GrindInstances

namespace A154258.SparseOrbit

noncomputable def cyclicCharacter (d : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / d)

private theorem complex_character_separates (d : ℕ) (hd : 0 < d) (n a : ℕ) :
    cyclicCharacter d ^ n = cyclicCharacter d ^ a ↔ n % d = a % d := by
  have hroot : IsPrimitiveRoot (cyclicCharacter d) d :=
    Complex.isPrimitiveRoot_exp d (Nat.ne_of_gt hd)
  have reduce (t : ℕ) : cyclicCharacter d ^ t = cyclicCharacter d ^ (t % d) := by
    calc
      cyclicCharacter d ^ t = cyclicCharacter d ^ (t % d + d * (t / d)) := by rw [Nat.mod_add_div]
      _ = cyclicCharacter d ^ (t % d) := by
        rw [pow_add, pow_mul, hroot.pow_eq_one, one_pow, mul_one]
  rw [reduce n, reduce a]
  exact ⟨hroot.pow_inj (Nat.mod_lt _ hd) (Nat.mod_lt _ hd), congrArg _⟩

/-- A covering run of 3^k consecutive indices by k pairs of arithmetic
progressions forces the same k pairs to cover the entire subsequent ray. -/
theorem cyclic_gap (xs : List ClassPair) (start : ℕ)
    (covered : ∀ i < 3^xs.length, hitsAny xs (start+i)) :
    ∀ j, hitsAny xs (start+j) :=
  cyclic_gap_of_characters cyclicCharacter complex_character_separates
    (fun _ _ => mul_eq_zero) (fun _ _ => sub_eq_zero) one_ne_zero xs start covered

/-- Any 3^k consecutive indices suffice to test a putative cover of the
natural numbers by k pairs of arithmetic progressions. -/
theorem cyclic_cover_iff_window (xs : List ClassPair) (start : ℕ) :
    (∀ n, hitsAny xs n) ↔ (∀ i < 3^xs.length, hitsAny xs (start+i)) := by
  constructor
  · intro covers i _
    exact covers (start+i)
  · intro covered
    exact tail_covers_all xs start (cyclic_gap xs start covered)

#print axioms cyclic_cover_iff_window
#print axioms cyclic_gap

end A154258.SparseOrbit
