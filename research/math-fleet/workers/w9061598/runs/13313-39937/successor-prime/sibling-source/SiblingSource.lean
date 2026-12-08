import Mathlib

namespace E1052.SiblingSource

/-- Two factors congruent to minus one give a positive-offset representative of the source. -/
theorem sibling_identity {N k h t u M a b : ℤ} (hN : N+k = h*(t*u))
    (ht : t+1 = M*a) (hu : u+1 = M*b) :
    N = (h-k) + M * (h*(M*a*b-a-b)) := by
  have ht' : t = M*a-1 := by omega
  have hu' : u = M*b-1 := by omega
  rw [ht', hu'] at hN
  linear_combination hN

/-- A positive representative of an integer has size at least its nonnegative residue. -/
theorem positive_representative_ge {N M r D X e : ℤ}
    (hM : 0 < M) (hr : r < M) (hX : 0 < X)
    (hD : N = r+M*D) (he : N = X+M*e) : r ≤ X := by
  have hz : X-r = M*(D-e) := by linear_combination hD - he
  by_contra! h
  have hneg : D-e < 0 := by
    by_contra! hn
    have hp := mul_nonneg hM.le hn
    omega
  have hp := mul_nonpos_of_nonneg_of_nonpos hM.le (show D-e+1 ≤ 0 by omega)
  nlinarith

/-- A known residue and a lower bound on the product of two siblings cannot cross twice the source. -/
theorem sibling_column {N k h t u M a b r D B : ℤ}
    (hk : 0 < k) (hkN : k ≤ N) (hkh : k < h) (htu : 0 < t*u)
    (hN : N+k = h*(t*u)) (ht : t+1=M*a) (hu : u+1=M*b)
    (hM : 0 < M) (hr : r < M) (hD : N=r+M*D)
    (hB : 0 ≤ B) (hprod : B ≤ t*u) : r*B < 2*N := by
  have hrX := positive_representative_ge hM hr (show 0 < h-k by omega) hD
    (sibling_identity hN ht hu)
  have hlo : r*B ≤ (h-k)*(t*u) := mul_le_mul hrX hprod hB (by omega)
  have hhi : (h-k)*(t*u) < h*(t*u) :=
    mul_lt_mul_of_pos_right (show h-k<h by omega) htu
  omega

def residualC : ℤ := (2^3328+1)/((2^256+1)*13313*39937)

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Column 772 excludes a product at least two to the 2277 for two sibling factors. -/
theorem fixed_C_column_772 {k h t u : ℤ} (hk : 0<k) (hkN : k≤residualC)
    (hkh : k<h) (htu : 0<t*u) (hN : residualC+k=h*(t*u))
    (ht : (2:ℤ)^772 ∣ t+1) (hu : (2:ℤ)^772 ∣ u+1) : t*u < (2:ℤ)^2277 := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hu
  let M : ℤ := 2^772
  let r : ℤ := residualC%M
  let D : ℤ := residualC/M
  have hM : 0<M := by
    change 0 < (2 : ℤ)^772
    positivity
  have hr : r<M := by decide
  have hD : residualC=r+M*D := by decide
  have hB : 0 ≤ (2:ℤ)^2277 := by positivity
  have hcounter : 2*residualC ≤ r*(2:ℤ)^2277 := by decide
  by_contra! h
  exact (not_lt_of_ge hcounter) (sibling_column hk hkN hkh htu hN ha hb hM hr hD hB h)

end E1052.SiblingSource
