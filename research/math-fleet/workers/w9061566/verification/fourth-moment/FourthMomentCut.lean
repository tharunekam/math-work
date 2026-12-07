import H4FinalNative

/-! The centered integer fourth-moment identity and its linear tangents. -/

open Finset AdditiveCombinatorics

namespace Erdos28.FinsetCollision

private theorem natAbs_fourth (z : ℤ) : ((z.natAbs : ℕ) : ℤ)^4 = z^4 := by
  calc
    _ = (((z.natAbs : ℕ) : ℤ)^2)^2 := by ring
    _ = (z^2)^2 := by rw [Int.natCast_natAbs, sq_abs]
    _ = _ := by ring

/-- The sum and signed-difference fourth moments cancel their odd mixed monomials. -/
theorem centered_fourth_moment (T : Finset ℕ) (N : ℕ) (bounded : ∀ a ∈ T, a ≤ N)
    (u : ℤ) :
    (∑ s ∈ Finset.Iic (2*N), ((s:ℤ)-2*u)^4*(sumRep (T : Set ℕ) s:ℤ)) +
      2*(∑ h ∈ Finset.Icc 1 N, (h:ℤ)^4*(differenceRep T (h:ℤ):ℤ)) =
      4*(T.card:ℤ)*(∑ a ∈ T, ((a:ℤ)-u)^4) +
        12*(∑ a ∈ T, ((a:ℤ)-u)^2)^2 := by
  have hs := sum_kernel T N bounded (fun s => ((s:ℤ)-2*u)^4)
  have hd : (∑ p ∈ T ×ˢ T, (((((p.1:ℤ)-(p.2:ℤ)).natAbs:ℕ):ℤ)^4)) =
      2*(∑ h ∈ Finset.Icc 1 N, (h:ℤ)^4*(differenceRep T (h:ℤ):ℤ)) := by
    calc
      _ = (T.card:ℤ)*(0:ℤ)^4 +
          2*(∑ h ∈ Finset.Icc 1 N, (h:ℤ)^4*(differenceRep T (h:ℤ):ℤ)) :=
        difference_kernel T N bounded (fun h => (h:ℤ)^4)
      _ = _ := by ring
  let f (a : ℕ) : ℤ := ((a:ℤ)-u)^4
  let g (a : ℕ) : ℤ := ((a:ℤ)-u)^2
  have sep : (∑ p ∈ T ×ˢ T, (f p.1+f p.2)) = 2*(T.card:ℤ)*(∑ a ∈ T, f a) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have prod : (∑ p ∈ T ×ˢ T, g p.1*g p.2) = (∑ a ∈ T, g a)^2 := by
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [← hs, ← hd, ← Finset.sum_add_distrib]
  calc
    _ = ∑ p ∈ T ×ˢ T, (2*(f p.1+f p.2)+12*(g p.1*g p.2)) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Nat.cast_add, natAbs_fourth, f, g]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sep, prod]
      change 2*(2*(T.card:ℤ)*(∑ a ∈ T, f a)) + 12*(∑ a ∈ T, g a)^2 =
        4*(T.card:ℤ)*(∑ a ∈ T, f a) + 12*(∑ a ∈ T, g a)^2
      ring

/-- Every integer center c supplies a linear row in the multiplicities and indicators. -/
theorem fourth_moment_cut (T : Finset ℕ) (N : ℕ) (bounded : ∀ a ∈ T, a ≤ N)
    (u c : ℤ) :
    4*(T.card:ℤ)*(∑ a ∈ T, ((a:ℤ)-u)^4) +
      24*c*(∑ a ∈ T, ((a:ℤ)-u)^2) -
      (∑ s ∈ Finset.Iic (2*N), ((s:ℤ)-2*u)^4*(sumRep (T : Set ℕ) s:ℤ)) -
      2*(∑ h ∈ Finset.Icc 1 N, (h:ℤ)^4*(differenceRep T (h:ℤ):ℤ)) ≤ 12*c^2 := by
  nlinarith only [centered_fourth_moment T N bounded u,
    sq_nonneg ((∑ a ∈ T, ((a:ℤ)-u)^2)-c)]

end Erdos28.FinsetCollision

#print axioms Erdos28.FinsetCollision.centered_fourth_moment
#print axioms Erdos28.FinsetCollision.fourth_moment_cut
