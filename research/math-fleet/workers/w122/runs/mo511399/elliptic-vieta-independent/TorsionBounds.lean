import Init

namespace MO511399.TorsionBounds

noncomputable def e1 (r s t : Rat) := r+s+t
noncomputable def e2 (r s t : Rat) := r*s+r*t+s*t
noncomputable def e3 (r s t : Rat) := r*s*t
noncomputable def disc (r s t : Rat) := (e2 r s t)^2-4*(e1 r s t)*(e3 r s t)
noncomputable def g (r s t x : Rat) := (x+r)*(x+s)*(x+t)
noncomputable def gp (r s t x : Rat) := (x+r)*(x+s)+(x+r)*(x+t)+(x+s)*(x+t)

theorem square_nonnegative (v : Rat) : 0≤v^2 := by
  by_cases h : 0≤v
  · exact Rat.pow_nonneg h
  · have h' := Rat.pow_nonneg (n:=2) (show 0≤ -v by grind)
    grind

theorem product_bound {a b A B : Rat} (ha : 0≤a) (hA : a≤A)
    (hb : 0≤b) (hB : b≤B) : a*b≤A*B := by
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hA hb)
    (Rat.mul_le_mul_of_nonneg_left hB (Rat.le_trans ha hA))

theorem am_bound (u v w : Rat) :
    3*u*v*w*(u+v+w) ≤ (u*v+u*w+v*w)^2 := by
  have s₁ := square_nonnegative (u*v-u*w)
  have s₂ := square_nonnegative (u*w-v*w)
  have s₃ := square_nonnegative (v*w-u*v)
  grind

theorem doubling_lower {r s t x z : Rat} (hg : 0 < g r s t x)
    (hd : 4*g r s t x*z = (gp r s t x)^2-4*g r s t x*(e1 r s t+2*x)) :
    x-e1 r s t ≤ 4*z := by
  have hm := am_bound (x+r) (x+s) (x+t)
  by_cases hh : x-e1 r s t ≤ 4*z
  · exact hh
  · have hf := Rat.mul_pos hg (show 0 < x-e1 r s t-4*z by grind)
    unfold gp g e1 at *
    grind

theorem disc_upper {r s t : Rat} (ht : 0≤t) (hts : t≤s) (hsr : s≤r) :
    disc r s t ≤ (r*s)^2 := by
  have hs : 0≤s := Rat.le_trans ht hts
  have hr : 0≤r := Rat.le_trans hs hsr
  have a := Rat.mul_nonneg (show 0≤s-t by grind) (square_nonnegative (r-s))
  have b := Rat.mul_nonneg (show 0≤r-s by grind) (show 0≤r+s by grind)
  have c := Rat.mul_nonneg hr hs
  have d := Rat.mul_nonneg hs (show 0≤(r-s)*(r+s)+4*r*s by grind)
  have e := Rat.mul_nonneg ht (show 0≤2*r*s*(r+s)-t*(r-s)^2 by grind)
  unfold disc e1 e2 e3
  grind

theorem three_division_bound {r s t z : Rat} (ht : 0<t) (hts : t≤s) (hsr : s≤r)
    (hz : 0≤z)
    (h₃ : 3*z^4+4*(e1 r s t)*z^3+6*(e2 r s t)*z^2+12*(e3 r s t)*z=disc r s t) :
    z^2 < r*s := by
  have hs : 0<s := by grind
  have hr : 0<r := by grind
  have hrs := Rat.mul_pos hr hs
  have hrt := Rat.mul_pos hr ht
  have hst := Rat.mul_pos hs ht
  have hrst := Rat.mul_pos hrs ht
  have d := disc_upper (Rat.le_of_lt ht) hts hsr
  have h₁ := Rat.mul_nonneg (show 0≤e1 r s t by unfold e1; grind) (Rat.pow_nonneg (n:=3) hz)
  have h₂ := Rat.mul_nonneg (show 0≤e2 r s t by unfold e2; grind) (Rat.pow_nonneg (n:=2) hz)
  have h₄ := Rat.mul_nonneg (show 0≤e3 r s t by unfold e3; grind) hz
  by_cases h : z^2<r*s
  · exact h
  · have hgap := Rat.mul_nonneg (show 0≤z^2-r*s by grind)
                        (show 0≤z^2+r*s by have := square_nonnegative z; grind)
    have hrs2 := Rat.mul_pos hrs hrs
    grind

theorem four_division_bound {r s t z : Rat} (ht : 0<t) (hs : 0<s) (hr : 0<r)
    (hz : 0≤z) (h₄ : (z+t)^2=(r-t)*(s-t)) : z^2 < r*s := by
  have h := Rat.mul_pos ht (show 0<r+s+2*z by grind)
  have e : r*s-z^2 = t*(r+s+2*z) := by grind
  grind

noncomputable def normalizedNum (r s t : Rat) :=
  1-2*(e2 r s t)-8*(e3 r s t)+disc r s t
noncomputable def normalizedDen (r s t : Rat) := 4*(1+r)*(1+s)*(1+t)

theorem large_b_normalized {r s t : Rat} (hr : 0≤r) (hr' : r≤1)
    (hs : 0≤s) (hs' : s≤1/100) (ht : 0≤t) (ht' : t≤1/100) :
    11*normalizedDen r s t < 100*normalizedNum r s t := by
  have rs := product_bound hr hr' hs hs'
  have rt := product_bound hr hr' ht ht'
  have st := product_bound hs hs' ht ht'
  have rst := product_bound (Rat.mul_nonneg hr hs) rs ht ht'
  have e₁ : e1 r s t ≤ 102/100 := by unfold e1; grind
  have e₂ : e2 r s t ≤ 201/10000 := by unfold e2; grind
  have e₃ : e3 r s t ≤ 1/10000 := by unfold e3; grind
  have p := product_bound (show 0≤e1 r s t by unfold e1; grind) e₁
    (show 0≤e3 r s t by exact Rat.mul_nonneg (Rat.mul_nonneg hr hs) ht) e₃
  have sq := square_nonnegative (e2 r s t)
  have uv := product_bound (show 0≤1+r by grind) (show 1+r≤2 by grind)
    (show 0≤1+s by grind) (show 1+s≤101/100 by grind)
  have uvw := product_bound (Rat.mul_nonneg (show 0≤1+r by grind) (show 0≤1+s by grind)) uv
    (show 0≤1+t by grind) (show 1+t≤101/100 by grind)
  unfold normalizedNum normalizedDen disc
  grind

theorem normalized_numerator (r s t : Rat) :
    (gp r s t 1)^2-4*(g r s t 1)*(e1 r s t+2)=normalizedNum r s t := by
  simp only [gp,g,normalizedNum,disc,e1,e2,e3]
  grind

theorem three_division_equation {r s t z : Rat}
    (hd : 4*g r s t z*z=(gp r s t z)^2-4*g r s t z*(e1 r s t+2*z)) :
    3*z^4+4*(e1 r s t)*z^3+6*(e2 r s t)*z^2+12*(e3 r s t)*z=disc r s t := by
  simp only [gp,g,disc,e1,e2,e3] at *
  grind

#print axioms normalized_numerator
#print axioms three_division_equation
#print axioms doubling_lower
#print axioms three_division_bound
#print axioms four_division_bound
#print axioms large_b_normalized
end MO511399.TorsionBounds
