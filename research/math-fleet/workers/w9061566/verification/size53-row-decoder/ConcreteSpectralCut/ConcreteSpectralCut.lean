import SpectralCut
import SpectralTable

open Finset AdditiveCombinatorics

namespace Erdos28.SpectralTable

/-- Convert the checked lower triangle of the encoded matrix to a
sum/difference inequality on every finite set in the entire interval. -/
theorem Data.cut (d : Data)
    (tri : ∀ a b : ℕ, a < 329 → b ≤ a →
      2*d.feature a*d.feature b ≤ d.sumWeight (a+b)+d.diffWeight (a-b)+d.slack)
    (T : Finset ℕ) (bounded : ∀ a ∈ T, a ≤ 328) (y : ℤ) :
    -(∑ s ∈ Finset.Iic 656, d.sumWeight s*(sumRep (T : Set ℕ) s:ℤ)) -
      2*(∑ h ∈ Finset.Icc 1 328, d.diffWeight h*(Erdos28.FinsetCollision.differenceRep T (h:ℤ):ℤ)) +
      4*y*(∑ a ∈ T, d.feature a) ≤
      d.diffWeight 0*(T.card:ℤ)+2*y^2+d.slack*(T.card:ℤ)^2 := by
  apply Erdos28.FinsetCollision.spectral_cut T 328 bounded
  intro a ha b hb
  by_cases order : b ≤ a
  · have cast : (a:ℤ)-(b:ℤ)=((a-b:ℕ):ℤ) := (Int.ofNat_sub order).symm
    rw [cast]
    exact tri a b (by have := bounded a ha; omega) order
  · have rev : a ≤ b := by omega
    have cast : (a:ℤ)-(b:ℤ)=-((b-a:ℕ):ℤ) := by rw [Int.ofNat_sub rev]; ring
    rw [cast,Int.natAbs_neg,Nat.add_comm a b]
    calc
      2*d.feature a*d.feature b = 2*d.feature b*d.feature a := by ring
      _ ≤ _ := tri b a (by have := bounded b hb; omega) rev

end Erdos28.SpectralTable

#print axioms Erdos28.SpectralTable.Data.cut
