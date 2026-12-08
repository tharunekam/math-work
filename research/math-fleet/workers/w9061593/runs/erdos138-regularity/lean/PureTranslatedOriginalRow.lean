import OriginalBandTriangle
import OriginalBandPurity

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- On a normalized original marked row, every acceptable scalar form recovers
the same mean mass after averaging its intercept. -/
theorem pure_translated_original_row {A K X : Type*} [Fintype A] [Fintype K]
    [AddCommGroup K] [DecidableEq K] [Fintype X]
    (I : Finset K) (hI : I.Nonempty) (S : Finset A) (Y outside : X → ℝ)
    (v : A → X → K) {ε : ℝ} (ep : 0 < ε) (np : ∀ x, 0 ≤ Y x)
    (op : ∀ x, 0 ≤ outside x) (one : (∑ x, Y x)=1) (loss : (∑ x, outside x) ≤ ε)
    (many : 3*Fintype.card A ≤ 4*S.card) :
    let κ := (I.card:ℝ)/Fintype.card K
    let mass (t : A × K) := ∑ x, Y x*bandTriangle I (v t.1 x-t.2)
    let bad (t : A × K) := ∑ x, outside x*bandTriangle I (v t.1 x-t.2)
    let B := (S ×ˢ (univ : Finset K)).filter (fun t => κ/4 ≤ mass t ∧ bad t ≤ 8*ε*mass t)
    3*(I.card:ℝ)*Fintype.card A/8 ≤ (B.card:ℝ) := by
  classical
  intro κ mass bad B
  let n : ℝ := Fintype.card A
  let p : ℝ := Fintype.card K
  have pp : 0 < p := by
    dsimp only [p]
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have kp : 0 ≤ κ := div_nonneg (Nat.cast_nonneg _) pp.le
  have units : κ*(n*p)=(I.card:ℝ)*n := by dsimp only [κ,n,p]; field_simp
  have ratio : 3*n ≤ 4*(S.card:ℝ) := by
    dsimp only [n]
    exact_mod_cast many
  have sc : (S.card:ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast card_le_univ S
  have card : ((S ×ˢ (univ : Finset K)).card:ℝ) ≤ n*p := by
    rw [card_product,card_univ,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right sc pp.le
  have cap (t : A × K) : mass t ≤ 1 := by
    rw [←one]
    apply sum_le_sum
    intro x _
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (band_triangle_range I hI (v t.1 x-t.2)).2 (np x))
  have pos (t : A × K) : 0 ≤ bad t := sum_nonneg (fun x _ =>
    mul_nonneg (op x) (band_triangle_range I hI _).1)
  have avg (Z : X → ℝ) :
      (∑ t ∈ S ×ˢ (univ : Finset K), ∑ x, Z x*bandTriangle I (v t.1 x-t.2)) =
        (S.card:ℝ)*((∑ x, Z x)*I.card) := by
    rw [sum_product]
    simp_rw [exact_band_original_mass I hI Z]
    simp
  have total : 3*κ*(n*p)/4 ≤ ∑ t ∈ S ×ˢ (univ : Finset K), mass t := by
    change _ ≤ ∑ t ∈ S ×ˢ (univ : Finset K), ∑ x, Y x*bandTriangle I (v t.1 x-t.2)
    rw [avg,one,one_mul]
    nlinarith only [units,mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg I.card)]
  have cut : (∑ t ∈ S ×ˢ (univ : Finset K), bad t) ≤ ε*κ*(n*p) := by
    change (∑ t ∈ S ×ˢ (univ : Finset K), ∑ x, outside x*bandTriangle I (v t.1 x-t.2)) ≤ _
    rw [avg]
    calc
      _ ≤ (S.card:ℝ)*(ε*I.card) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg I.card)) (Nat.cast_nonneg _)
      _ ≤ n*(ε*I.card) := mul_le_mul_of_nonneg_right sc (mul_nonneg ep.le (Nat.cast_nonneg _))
      _ = ε*(κ*(n*p)) := by rw [units]; ring
      _ = _ := by ring
  have result := many_pure_original_band_tests (S ×ˢ (univ : Finset K)) mass bad kp ep card
    (fun t _ => cap t) (fun t _ => pos t) total cut
  calc
    _ = 3*(κ*(n*p))/8 := by rw [units]; dsimp only [n]; ring
    _ = 3*κ*(n*p)/8 := by ring
    _ ≤ _ := result

end E138Regularity.PhysicalProbeSampling
