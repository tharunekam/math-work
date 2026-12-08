import lemmas.SunDyadicFamily
import lemmas.SunDyadicExponent
import lemmas.SunDyadicCount

/-! Near-linear lower bounds for the number of represented values whose
least restricted second root is 3125 in every sufficiently large dyadic
interval. -/

namespace SunDyadicNearLinear
open SunBaseNine.CoverBudget SunChannel3125

private theorem dense_room {X E d : Nat} (hd : 0<d)
    (cap : coordinateModulus E ^ (12*d) < X) :
    16*coordinateModulus E ≤ X.sqrt := by
  let G := coordinateModulus E
  have gp : 0<G := SunBaseNine.Family.coordinate_modulus_positive E
  have sixteen : 16≤G := Nat.le_trans (by decide : 16≤M)
    (Nat.le_of_dvd gp (progression_modulus_dvd E))
  have small := Nat.pow_le_pow_right (n:=G) gp (show 4≤12*d by omega)
  have sq : (16*G)*(16*G) ≤ X := by
    calc
      (16*G)*(16*G) ≤ (G*G)*(G*G) := Nat.mul_le_mul (Nat.mul_le_mul_right G sixteen)
        (Nat.mul_le_mul_right G sixteen)
      _ = G^4 := by simp [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ X := Nat.le_trans small (Nat.le_of_lt cap)
  change 16*G ≤ X.sqrt
  apply Nat.le_of_not_gt
  intro bad
  have hi := Nat.lt_succ_sqrt X
  have absurd := Nat.mul_le_mul bad bad
  omega

/-- For each positive integer d and all sufficiently large X, a strictly
increasing list inside (X,2X) witnesses at least X^(1-1/d) distinct
represented n ≡ 7 (mod 8) with least restricted second root exactly 3125. -/
theorem many_minimum_3125 (d : Nat) (hd : 0<d) :
    ∃ X₀ : Nat, ∀ X ≥ X₀, ∃ xs : List Nat,
      xs.Pairwise (· < ·) ∧ X^(d-1) ≤ xs.length^d ∧
      ∀ n ∈ xs, X<n ∧ n<2*X ∧ n%8=7 ∧ IsLeastSecond n 3125 := by
  obtain ⟨start,classes⟩ := SunBaseNine.Family.eventual_coordinate_classes
  obtain ⟨B,cut⟩ := SunDyadicFamily.dyadic_cutoff (12*d) start
  obtain ⟨H,absorb⟩ := SunDyadicExponent.eventual_absorb (2^33) d hd
  refine ⟨max (max B H) (8*(T+2)+16),?_⟩
  intro X large
  have first := Nat.le_trans (Nat.le_max_left ..) large
  have hB := Nat.le_trans (Nat.le_max_left ..) first
  have hH := Nat.le_trans (Nat.le_max_right ..) first
  have hT := Nat.le_trans (Nat.le_max_right ..) large
  obtain ⟨E,ready,hit,_,cap⟩ := cut X hB
  obtain ⟨a,b,controls⟩ := classes E ready
  let G := coordinateModulus E
  have gp : 0<G := SunBaseNine.Family.coordinate_modulus_positive E
  obtain ⟨xs,sorted,count,good⟩ := SunDyadicCount.dense_values T X G a b gp
    (by omega) (by omega) (dense_room hd cap)
  have size := absorb X hH G (X.log2+3) xs.length cap (Nat.le_refl ..) count
  refine ⟨xs,sorted,size,?_⟩
  intro n hn
  obtain ⟨lo,hi,x,y,hx,hy,eq⟩ := good n hn
  exact ⟨lo,hi,eq.symm ▸ controls x y hx hy (eq ▸ Nat.lt_trans hi hit)⟩

end SunDyadicNearLinear

#print axioms SunDyadicNearLinear.many_minimum_3125
