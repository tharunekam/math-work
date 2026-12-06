import MathFleet.W114.OneStep

/-! A horizon-free consequence of TheBarLab's local price constraints. -/
open Finset

namespace MathFleet.W406.ForcedPrice
open MathFleet.W114

/-- Every eligible prime at or beyond the cutoff has a price lower bound.
For primes past the horizon, the floor on any consumed resource suffices. -/
theorem horizonFree {b c D z H e k j q : ℕ} {X U : Finset ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds b c D X z H e cost rate) (hk : 1 ≤ k) (hj : j ≤ c)
    (hU : U ∈ X.powerset) (heq : 2^k * 3^j * (∏ f∈U,f) = q+1)
    (hq : z ≤ q) (prime : q.Prime) (used : j ≠ 0 ∨ U.Nonempty) :
    2/((q:ℚ)-1) ≤ (j:ℚ)*rate + ∑ f∈U,cost f := by
  obtain ⟨_,hH,_,hr,hc,_,_,prices,_⟩ := row
  by_cases inside : q ≤ H
  · have productPos : 0 < 3^j * (∏ f∈U,f) := by
      by_contra! zero
      have zero' : 3^j * (∏ f∈U,f) = 0 := by omega
      rw [Nat.mul_assoc,zero',Nat.mul_zero] at heq
      omega
    have bound : 2^k ≤ H+1 := calc
      2^k ≤ 2^k * (3^j*(∏ f∈U,f)) := Nat.le_mul_of_pos_right _ productPos
      _ = q+1 := by simpa only [Nat.mul_assoc] using heq
      _ ≤ H+1 := Nat.succ_le_succ inside
    let ki : Fin ((H+1).log2+1) :=
      ⟨k,Nat.lt_succ_of_le ((Nat.le_log2 (Nat.succ_ne_zero H)).2 bound)⟩
    let ji : Fin (c+1) := ⟨j,by omega⟩
    have value : candidate ki.val ji.val U = q := by
      change 2^k * 3^j * (∏ f∈U,f) - 1 = q
      omega
    have offer := prices ki ji U hU
    dsimp only at offer
    rw [value] at offer
    exact offer hk hq inside prime used
  · have Hpos : (0:ℚ) < (H:ℚ)-1 := by
      have Hlower : (1:ℚ) < H := by exact_mod_cast (show 1<H by omega)
      linarith
    have ordered : (H:ℚ)-1 ≤ (q:ℚ)-1 := by
      have le : H ≤ q := by omega
      exact sub_le_sub_right (Nat.cast_le.mpr le) 1
    have floorBound : 2 / ((q:ℚ)-1) ≤ 2 / ((H:ℚ)-1) :=
      div_le_div_of_nonneg_left (by norm_num) Hpos ordered
    have floorNonneg : 0 ≤ 2/((H:ℚ)-1) := div_nonneg (by norm_num) Hpos.le
    have subset := Finset.mem_powerset.mp hU
    have costsNonneg : ∀ f∈U, 0 ≤ cost f := fun f hf => floorNonneg.trans (hc f (subset hf))
    have sumNonneg : 0 ≤ ∑ f∈U,cost f := Finset.sum_nonneg costsNonneg
    have rateNonneg := floorNonneg.trans hr
    rcases used with hj' | ⟨f,hf⟩
    · have oneLe : (1:ℚ) ≤ j := by exact_mod_cast (show 1≤j by omega)
      have mulBound := mul_le_mul_of_nonneg_right oneLe rateNonneg
      simpa only [one_mul] using
        (le_trans (floorBound.trans hr) (le_trans (by simpa only [one_mul] using mulBound)
                                                 (le_add_of_nonneg_right sumNonneg)))
    · have costLe : cost f ≤ ∑ y∈U,cost y := Finset.single_le_sum costsNonneg hf
      have jNonneg : 0 ≤ (j:ℚ)*rate := mul_nonneg (by positivity) rateNonneg
      exact (floorBound.trans (hc f (subset hf))).trans
        (costLe.trans (le_add_of_nonneg_left jNonneg))

end MathFleet.W406.ForcedPrice
