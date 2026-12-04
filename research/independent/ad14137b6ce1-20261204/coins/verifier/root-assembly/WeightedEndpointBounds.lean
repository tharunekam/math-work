import CorridorBinArithmetic

open Finset
open scoped BigOperators

namespace IndependentCoins489584.WeightedEndpoints

theorem rational_endpoint_sum (f : ℕ → ℚ) (R : ℕ)
    (h : MonotoneOn f (Set.Icc 0 R) ∨ AntitoneOn f (Set.Icc 0 R)) :
    (∑ j ∈ range R, max (f j) (f (j+1))) =
      (∑ j ∈ range R, f j)+max 0 (f R-f 0) := by
  have hi (j : ℕ) (hj : j∈range R) : j∈Set.Icc 0 R ∧ j+1∈Set.Icc 0 R := by
    have hjR := mem_range.mp hj
    simp only [Set.mem_Icc]
    omega
  have hzero : 0∈Set.Icc 0 R := by simp
  have hR : R∈Set.Icc 0 R := by simp
  rcases h with hup | hdown
  · have heq : (∑ j ∈ range R, max (f j) (f (j+1))) = ∑ j ∈ range R, f (j+1) :=
      sum_congr rfl fun j hj => max_eq_right (hup (hi j hj).1 (hi j hj).2 (by omega))
    have hend := hup hzero hR (Nat.zero_le R)
    have he1 := sum_range_succ f R
    have he2 := sum_range_succ' f R
    rw [heq,max_eq_right (by linarith : 0≤f R-f 0)]
    linarith
  · have heq : (∑ j ∈ range R, max (f j) (f (j+1))) = ∑ j ∈ range R, f j :=
      sum_congr rfl fun j hj => max_eq_left (hdown (hi j hj).1 (hi j hj).2 (by omega))
    have hend := hdown hzero hR (Nat.zero_le R)
    rw [heq,max_eq_left (by linarith : f R-f 0≤0),add_zero]

/-- Convex column bounds and endpoint variation suffice; no estimate charges
    the full row twice. This is the source of the sharper tail constants. -/
theorem monotone_array_endpoint_bound {ι : Type*} (I : Finset ι) (R : ℕ)
    (f : ι → ℕ → ℚ) (A J : ℚ)
    (hrows : ∀ i∈I, MonotoneOn (f i) (Set.Icc 0 R) ∨
      AntitoneOn (f i) (Set.Icc 0 R))
    (hcolumns : ∀ j∈range R, (∑ i∈I, f i j)≤A)
    (hvariation : (∑ i∈I, max 0 (f i R-f i 0))≤J) :
    (∑ i∈I, ∑ j∈range R, max (f i j) (f i (j+1)))≤(R:ℚ)*A+J := by
  calc
    _ = ∑ i∈I, ((∑ j∈range R, f i j)+max 0 (f i R-f i 0)) :=
      sum_congr rfl fun i hi => rational_endpoint_sum (f i) R (hrows i hi)
    _ = (∑ j∈range R, ∑ i∈I, f i j)+(∑ i∈I, max 0 (f i R-f i 0)) := by
      rw [sum_add_distrib,Finset.sum_comm]
    _ ≤ (∑ _j∈range R, A)+J :=
      add_le_add (sum_le_sum hcolumns) hvariation
    _ = _ := by simp

theorem convex_square_le (a b u : ℚ) (hu : 0≤u) (hu1 : u≤1) :
    ((1-u)*a+u*b)^2≤(1-u)*a^2+u*b^2 := by
  have h := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hu1)) (sq_nonneg (a-b))
  nlinarith

theorem interpolation_order (a b : ℚ) (p : ℕ → ℚ) (R : ℕ)
    (hp : MonotoneOn p (Set.Icc 0 R)) :
    MonotoneOn (fun j => (1-p j)*a+p j*b) (Set.Icc 0 R) ∨
      AntitoneOn (fun j => (1-p j)*a+p j*b) (Set.Icc 0 R) := by
  rcases le_total a b with hab | hba
  · left
    intro i hi j hj hij
    have hpij := hp hi hj hij
    nlinarith [mul_nonneg (sub_nonneg.mpr hpij) (sub_nonneg.mpr hab)]
  · right
    intro i hi j hj hij
    have hpij := hp hi hj hij
    nlinarith [mul_nonneg (sub_nonneg.mpr hpij) (sub_nonneg.mpr hba)]

private theorem interpolation_parameter (p : ℕ → ℚ) (R : ℕ)
    (hp : MonotoneOn p (Set.Icc 0 R)) (h0 : p 0=0) (hR : p R=1)
    (j : ℕ) (hj : j∈Set.Icc 0 R) : 0≤p j ∧ p j≤1 := by
  have hlo := hp (by simp : 0∈Set.Icc 0 R) hj (Nat.zero_le j)
  have hhi := hp hj (by simp : R∈Set.Icc 0 R) hj.2
  simpa [h0,hR] using And.intro hlo hhi

theorem interpolated_first_moment {ι : Type*} (I : Finset ι) (R : ℕ)
    (a b : ι → ℚ) (p : ℕ → ℚ) (A J : ℚ)
    (hp : MonotoneOn p (Set.Icc 0 R)) (h0 : p 0=0) (hR : p R=1)
    (ha : (∑ i∈I, a i)≤A) (hb : (∑ i∈I, b i)≤A)
    (hJ : (∑ i∈I, max 0 (b i-a i))≤J) :
    (∑ i∈I, ∑ j∈range R,
      max ((1-p j)*a i+p j*b i) ((1-p (j+1))*a i+p (j+1)*b i))≤(R:ℚ)*A+J := by
  apply monotone_array_endpoint_bound I R (fun i j => (1-p j)*a i+p j*b i) A J
  · intro i _
    exact interpolation_order (a i) (b i) p R hp
  · intro j hj
    have hpr := interpolation_parameter p R hp h0 hR j (by have h := mem_range.mp hj; constructor <;> omega)
    calc
      _ = (1-p j)*(∑ i∈I, a i)+p j*(∑ i∈I, b i) := by
        rw [sum_add_distrib,←mul_sum,←mul_sum]
      _ ≤ (1-p j)*A+p j*A := add_le_add
        (mul_le_mul_of_nonneg_left ha (by linarith [hpr.2]))
        (mul_le_mul_of_nonneg_left hb hpr.1)
      _ = A := by ring
  · simpa only [h0,hR,sub_zero,sub_self,one_mul,zero_mul,add_zero,zero_add] using hJ

theorem interpolated_second_moment {ι : Type*} (I : Finset ι) (R : ℕ)
    (a b : ι → ℚ) (p : ℕ → ℚ) (A J : ℚ)
    (hp : MonotoneOn p (Set.Icc 0 R)) (h0 : p 0=0) (hR : p R=1)
    (ha0 : ∀ i∈I, 0≤a i) (hb0 : ∀ i∈I, 0≤b i)
    (ha : (∑ i∈I, (a i)^2)≤A) (hb : (∑ i∈I, (b i)^2)≤A)
    (hJ : (∑ i∈I, max 0 ((b i)^2-(a i)^2))≤J) :
    (∑ i∈I, ∑ j∈range R,
      max (((1-p j)*a i+p j*b i)^2) (((1-p (j+1))*a i+p (j+1)*b i)^2))≤(R:ℚ)*A+J := by
  apply monotone_array_endpoint_bound I R (fun i j => ((1-p j)*a i+p j*b i)^2) A J
  · intro i hi
    have hn (j : ℕ) (hj : j∈Set.Icc 0 R) : 0≤(1-p j)*a i+p j*b i := by
      have hpr := interpolation_parameter p R hp h0 hR j hj
      exact add_nonneg (mul_nonneg (by linarith [hpr.2]) (ha0 i hi)) (mul_nonneg hpr.1 (hb0 i hi))
    rcases interpolation_order (a i) (b i) p R hp with hup | hdown
    · exact Or.inl (fun j hj l hl hjl => pow_le_pow_left₀ (hn j hj) (hup hj hl hjl) 2)
    · exact Or.inr (fun j hj l hl hjl => pow_le_pow_left₀ (hn l hl) (hdown hj hl hjl) 2)
  · intro j hj
    have hpr := interpolation_parameter p R hp h0 hR j (by have h := mem_range.mp hj; constructor <;> omega)
    calc
      _ ≤ ∑ i∈I, ((1-p j)*(a i)^2+p j*(b i)^2) :=
        sum_le_sum fun i _ => convex_square_le (a i) (b i) (p j) hpr.1 hpr.2
      _ = (1-p j)*(∑ i∈I, (a i)^2)+p j*(∑ i∈I, (b i)^2) := by
        rw [sum_add_distrib,←mul_sum,←mul_sum]
      _ ≤ (1-p j)*A+p j*A := add_le_add
        (mul_le_mul_of_nonneg_left ha (by linarith [hpr.2]))
        (mul_le_mul_of_nonneg_left hb hpr.1)
      _ = A := by ring
  · simpa only [h0,hR,sub_zero,sub_self,one_mul,zero_mul,add_zero,zero_add] using hJ

end IndependentCoins489584.WeightedEndpoints

#print axioms IndependentCoins489584.WeightedEndpoints.rational_endpoint_sum
#print axioms IndependentCoins489584.WeightedEndpoints.monotone_array_endpoint_bound
#print axioms IndependentCoins489584.WeightedEndpoints.convex_square_le
#print axioms IndependentCoins489584.WeightedEndpoints.interpolated_first_moment
#print axioms IndependentCoins489584.WeightedEndpoints.interpolated_second_moment
