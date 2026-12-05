import Init
namespace SixInputs.PositiveDoubles

theorem force_b (b v y : Int) (hb : 1 < b) (hv : 0 < v) (hy : 0 ≤ y)
    (hsize : b < 5*(4*v+1)) (hsquare : y^2=b*(v+1)*(b*v+1)) :
    b=4*v+4 := by
  let K := (2*v+1)*b+1
  let k := K-2*y
  have bvpos : 0 < b*v := Int.mul_pos (by omega) hv
  have hplus : 0 < K+2*y := by dsimp [K]; grind
  have hdiff : 0 < (b-1)^2 := by have := Int.mul_pos (show 0<b-1 by omega) (show 0<b-1 by omega); grind
  have norm : k*(K+2*y) = (b-1)^2 := by dsimp [k,K]; grind
  have kp : 0 < k := by
    by_cases pos : 0<k
    · exact pos
    · have := Int.mul_nonpos_of_nonpos_of_nonneg (show k≤0 by omega) (Int.le_of_lt hplus)
      omega
  have ybig : b*v < y := by
    by_cases big : b*v < y
    · exact big
    · have contra := Int.mul_nonneg (show 0≤b*v-y by omega) (show 0≤b*v+y by omega)
      have p := Int.mul_pos (show 0<b by omega) bvpos
      grind
  have base : (4*v+1)*b < K+2*y := by dsimp [K]; grind
  have thin : k*(4*v+1)<b := by
    have s := Int.mul_lt_mul_of_pos_left base kp
    have hh : (k*(4*v+1))*b < b*b := by grind
    exact Int.lt_of_mul_lt_mul_right hh (by omega)
  have kmax : k<5 := by
    have h1 : k*(4*v+1)<5*(4*v+1) := by omega
    exact Int.lt_of_mul_lt_mul_right h1 (by omega)
  have dv : b ∣ (k-1)^2 := by
    refine ⟨(4*v+2)*k+2-b,?_⟩
    have norm2 : k*(2*K-k)=(b-1)^2 := by
      calc
        k*(2*K-k) = k*(K+2*y) := by dsimp [k]; grind
        _ = _ := norm
    dsimp [K] at norm2
    grind
  have k1 : k=1 := by
    by_cases hh : k=1
    · exact hh
    · have kd : 0<(k-1)^2 := by have := Int.mul_pos (show 0<k-1 by omega) (show 0<k-1 by omega); grind
      have ble := Int.le_of_dvd kd dv
      have bound := Int.mul_nonneg (show 0≤4-k by omega) (show 0≤k+2 by omega)
      have low := Int.mul_le_mul_of_nonneg_right (show 2≤k by omega) (show 0≤4*v+1 by omega)
      grind
  have zz : b*(b-(4*v+4))=0 := by
    have norm2 : k*(2*K-k)=(b-1)^2 := by
      calc
        k*(2*K-k)=k*(K+2*y) := by dsimp [k]; grind
        _ = _ := norm
    rw [k1] at norm2
    dsimp [K] at norm2
    grind
  have : b*(b-(4*v+4))=b*0 := by simpa using zz
  have e := Int.eq_of_mul_eq_mul_left (by omega : b≠0) this
  omega

#print axioms force_b
end SixInputs.PositiveDoubles
