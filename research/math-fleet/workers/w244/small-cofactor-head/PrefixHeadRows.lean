namespace OMA.A093811Tail
open Finset

/-- The numerator of the seven complete decades, over 9^8. -/
theorem h4_seven_decades :
    (∑ i ∈ range 7, 5^(2+i) * 9^(8-(2+i))) = 29405275 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- The registered H4 numeric threshold for every three-digit prefix from 100 through 159. -/
theorem h4_first_sixty_rows : ∀ i : Fin 60,
    let z := 100 + i.val
    let head := ∑ q ∈ Icc 1 99, digitP 3 (z/q)
    3000 * (head*(45^2*9^3)*9^8 + decadeNumerator (z/10)*29405275*9^3) ≤
      3757*9^3*(45^2*9^3)*9^8 := by
  decide +kernel

/-- Aggregate the exact y-dependent bound for the seven middle decades in H4. -/
theorem h4_middle_bound {K n y : ℕ} (hK : 18 ≤ K) (hyl : 10 ≤ y) (hyu : y ≤ 99)
    (hnlo : y*10^(K-2) ≤ n) (hnhi : n < (y+1)*10^(K-2)) :
    ((45^2*9^3)*9^8)*(∑ i ∈ range 7, ∑ v ∈ cofactorGroup n (2+i) 10 100, weight v) ≤
      (9^K*decadeNumerator y)*29405275 := by
  let B := fun d => ∑ v ∈ cofactorGroup n d 10 100, weight v
  let C : ℕ := 45^2*9^3
  have each (i : ℕ) (hi : i ∈ range 7) :
      (C*9^8)*B (2+i) ≤ (9^K*decadeNumerator y)*(5^(2+i)*9^(8-(2+i))) := by
    have hi7 := mem_range.mp hi
    have hp : (9:ℕ)^(8-(2+i))*9^(2+i) = 9^8 := by
      rw [←Nat.pow_add,show 8-(2+i)+(2+i)=8 by omega]
    have band := decade_numerator_bound (K:=K) (n:=n) (d:=2+i) (y:=y)
      (by omega) (by omega) (by omega) hyl hyu hnlo hnhi
    calc
      (C*9^8)*B (2+i) = 9^(8-(2+i))*(C*9^(2+i)*B (2+i)) := by rw [←hp]; ring
      _ ≤ 9^(8-(2+i))*((9^K*5^(2+i))*decadeNumerator y) := Nat.mul_le_mul_left _ band
      _ = _ := by ring
  have combined := Finset.sum_le_sum each
  simp only [← Finset.mul_sum] at combined
  rw [h4_seven_decades] at combined
  exact combined

end OMA.A093811Tail
