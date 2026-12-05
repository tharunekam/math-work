import Init.Data.Int.Lemmas

namespace W122.SymmetricGap

def coeff (k : Int) : Int := 3*k^4+10*k^2+3
def lead (m k : Int) : Int := 2*m^3-3*(k^2-1)*m
def remn (m k : Int) : Int := coeff k*m^2-4*(k^2-1)*(k^2+1)^2
def value (m k : Int) : Int :=
  (1+(m-k)^2)*(1+(m-k)*(m+k))*(1+(m+k)^2)

theorem rungeIdentity (m k : Int) :
    4*value m k - (lead m k)^2 = remn m k := by
  unfold value lead remn coeff
  grind

private theorem squareMono {x y : Int} (hx : 0≤x) (hxy : x≤y) : x^2≤y^2 := by
  have p := Int.mul_nonneg (show 0≤y-x by omega) (show 0≤y+x by omega)
  have e : y^2-x^2=(y-x)*(y+x) := by grind
  omega

private theorem betweenSquares {q h d : Int} (hq : 0≤q) (hd : 0<d) (hu : d≤2*h)
    (e : q^2=h^2+d) : False := by
  have hh : 0≤h := by omega
  by_cases l : q≤h
  · have p := squareMono hq l
    omega
  · have p := squareMono (show 0≤h+1 by omega) (show h+1≤q by omega)
    have v : (h+1)^2=h^2+2*h+1 := by grind
    omega

theorem gapBound (m k y : Int) (hk : 0<k) (hm : k<m) (hy : 0≤y)
    (square : y^2=value m k) : 4*m < coeff k + 4 := by
  apply Classical.byContradiction
  intro h
  have h4 : 4≤4*m-coeff k := by omega
  have k2 : 1≤k^2 := by
    have v := squareMono (x:=1) (y:=k) (by decide) (by omega)
    simpa using v
  have k4 : 0≤k^4 := by
    have v := Int.sq_nonneg (k^2)
    have e : (k^2)^2=k^4 := by grind
    omega
  have ksmall : k≤k^2 := by
    have p := Int.mul_nonneg (show 0≤k by omega) (show 0≤k-1 by omega)
    have e : k*(k-1)=k^2-k := by grind
    omega
  have cbig : 8*k^2≤coeff k := by unfold coeff; omega
  have mlarge : 2*k^2≤m := by omega
  have m2 : 4*k^2≤m^2 := by
    have v := squareMono (x:=2*k) (y:=m) (by omega) (by omega)
    have e : (2*k)^2=4*k^2 := by grind
    omega
  have csep : (k^2+1)^2 < coeff k := by
    have e : (k^2+1)^2=k^4+2*k^2+1 := by grind
    unfold coeff
    omega
  have zpos : 0 < coeff k := by omega
  have zm := Int.mul_le_mul_of_nonneg_left m2 (show 0≤coeff k by omega)
  have zn := Int.mul_lt_mul_of_pos_right csep (show 0<4*k^2 by omega)
  have zk := Int.mul_le_mul_of_nonneg_right (show 4*(k^2-1)≤4*k^2 by omega) (Int.sq_nonneg (k^2+1))
  have low : 0<remn m k := by
    unfold remn
    grind
  have um := Int.mul_le_mul_of_nonneg_right h4 (Int.sq_nonneg m)
  have un := Int.mul_nonneg (show 0≤m by omega) (show 0≤4*m-6*(k^2-1) by omega)
  have uk := Int.mul_nonneg (show 0≤4*(k^2-1) by omega) (Int.sq_nonneg (k^2+1))
  have up : remn m k≤2*lead m k := by
    unfold remn lead
    grind
  have e := rungeIdentity m k
  have eq : (2*y)^2=(lead m k)^2+remn m k := by
    have t : (2*y)^2=4*y^2 := by grind
    omega
  exact betweenSquares (show 0≤2*y by omega) low up eq

#print axioms rungeIdentity
#print axioms gapBound
end W122.SymmetricGap
