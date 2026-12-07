import H4FinalNative

/-! Integer first, second and parity moments of the cap-certificate histograms. -/

open Finset AdditiveCombinatorics

namespace Erdos28.FinsetCollision

private theorem pair_separable (T : Finset ℕ) (f : ℕ → ℤ) :
    (∑ p ∈ T ×ˢ T, (f p.1+f p.2)) = 2*(T.card:ℤ)*(∑ a ∈ T, f a) := by
  rw [Finset.sum_product]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem first_moment (T : Finset ℕ) (N : ℕ) (bounded : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), (s:ℤ)*(sumRep (T : Set ℕ) s:ℤ)) =
      2*(T.card:ℤ)*(∑ a ∈ T, (a:ℤ)) := by
  calc
    _ = ∑ p ∈ T ×ˢ T, ((p.1+p.2:ℕ):ℤ) :=
      (sum_kernel T N bounded (fun s => (s:ℤ))).symm
    _ = _ := by simpa only [Nat.cast_add] using pair_separable T (fun a => (a:ℤ))

theorem second_moment (T : Finset ℕ) (N : ℕ) (bounded : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), (s:ℤ)^2*(sumRep (T : Set ℕ) s:ℤ)) +
      2*(∑ h ∈ Finset.Icc 1 N, (h:ℤ)^2*(differenceRep T (h:ℤ):ℤ)) =
      4*(T.card:ℤ)*(∑ a ∈ T, (a:ℤ)^2) := by
  have hs := sum_kernel T N bounded (fun s => (s:ℤ)^2)
  have hd : (∑ p ∈ T ×ˢ T, (((((p.1:ℤ)-(p.2:ℤ)).natAbs:ℕ):ℤ)^2)) =
      2*(∑ h ∈ Finset.Icc 1 N, (h:ℤ)^2*(differenceRep T (h:ℤ):ℤ)) := by
    calc
      _ = (T.card:ℤ)*(0:ℤ)^2 +
          2*(∑ h ∈ Finset.Icc 1 N, (h:ℤ)^2*(differenceRep T (h:ℤ):ℤ)) :=
        difference_kernel T N bounded (fun h => (h:ℤ)^2)
      _ = _ := by ring
  rw [← hs, ← hd, ← Finset.sum_add_distrib]
  calc
    _ = ∑ p ∈ T ×ˢ T, (2:ℤ)*((p.1:ℤ)^2+(p.2:ℤ)^2) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Nat.cast_add, Int.natCast_natAbs, sq_abs]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, pair_separable T (fun a => (a:ℤ)^2)]
      ring

private theorem same_parity (a b : ℕ) : (a+b)%2 = ((a:ℤ)-(b:ℤ)).natAbs%2 := by
  rcases le_total a b with h | h
  · have e : (a:ℤ)-(b:ℤ) = -((b-a:ℕ):ℤ) := by rw [Nat.cast_sub h]; ring
    rw [e, Int.natAbs_neg]
    change (a+b)%2=(b-a)%2
    omega
  · have e : (a:ℤ)-(b:ℤ) = ((a-b:ℕ):ℤ) := (Nat.cast_sub h).symm
    rw [e]
    change (a+b)%2=(a-b)%2
    omega

theorem odd_moment (T : Finset ℕ) (N : ℕ) (bounded : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), ((s%2:ℕ):ℤ)*(sumRep (T : Set ℕ) s:ℤ)) =
      2*(∑ h ∈ Finset.Icc 1 N, ((h%2:ℕ):ℤ)*(differenceRep T (h:ℤ):ℤ)) := by
  calc
    _ = ∑ p ∈ T ×ˢ T, (((p.1+p.2)%2:ℕ):ℤ) :=
      (sum_kernel T N bounded (fun s => ((s%2:ℕ):ℤ))).symm
    _ = ∑ p ∈ T ×ˢ T, (((((p.1:ℤ)-(p.2:ℤ)).natAbs%2:ℕ):ℤ)) := by
      apply Finset.sum_congr rfl
      intro p _
      exact congrArg (fun u : ℕ => (u:ℤ)) (same_parity p.1 p.2)
    _ = _ := by simpa using difference_kernel T N bounded (fun h => ((h%2:ℕ):ℤ))

end Erdos28.FinsetCollision

#print axioms Erdos28.FinsetCollision.first_moment
#print axioms Erdos28.FinsetCollision.second_moment
#print axioms Erdos28.FinsetCollision.odd_moment
