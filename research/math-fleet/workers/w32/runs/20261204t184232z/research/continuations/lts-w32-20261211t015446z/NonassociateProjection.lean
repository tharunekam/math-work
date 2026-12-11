
namespace Fleet661

/-- Exact normalized norm equality is a factored scalar equation. -/
theorem nonassoc_complement_factor {K : Type*} [CommRing K]
    (a b x y al be : K) :
    (x-a*al-b*be)^2+(1-a*be+b*al)^2 =
      (y-a*al+b*be)^2+(1-a*be-b*al)^2 ↔
    (x-y-2*b*be)*(x+y-2*a*al) = -4*b*al*(1-a*be) := by
  constructor <;> intro h <;> linear_combination h

/-- At a differing split prime actual norm equality forces the common projection to vanish. -/
theorem nonassoc_split_projection {K : Type*} [Field K]
    (a b x y al be : K) (hb : b ≠ 0) (h8 : (8:K) ≠ 0)
    (hN : a^2+b^2=0) (hx : b*x=a) (hy : b*y= -a)
    (hf : (x-y-2*b*be)*(x+y-2*a*al) = -4*b*al*(1-a*be)) :
    al=0 := by
  have hs0 : b*(x+y)=0 := by linear_combination hx+hy
  have hs : x+y=0 := (mul_eq_zero.mp hs0).resolve_left hb
  have hd : b*(x-y)=2*a := by linear_combination hx-hy
  have hc : b*((x-y-2*b*be)*(x+y-2*a*al)) =
      (2*a-2*b^2*be)*(-2*a*al) := by
    calc
      b*((x-y-2*b*be)*(x+y-2*a*al)) =
          (b*(x-y)-2*b^2*be)*(x+y-2*a*al) := by ring
      _ = _ := by rw [hd,hs,zero_sub]
  have hz : (8*b^2)*al=0 := by
    linear_combination b*hf-hc+4*al*hN
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h8 (pow_ne_zero 2 hb))

/-- Full-complement rational support gives the signed divisor equation. -/
theorem nonassoc_divisor_decode (a b M E j k al be ell d e : ℤ)
    (hM : M ≠ 0) (hE : E ≠ 0) (hd : d=2*M*j) (he : e=2*E*k)
    (ha : al=M*E*ell) (hf : d*e= -4*b*al*(1-a*be)) :
    j*k= -b*ell*(1-a*be) := by
  rw [hd,he,ha] at hf
  have hh : (4*M*E)*(j*k+b*ell*(1-a*be))=0 := by
    linear_combination hf
  have h0 := (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℤ) ≠ 0) hM) hE)
  linear_combination h0

/-- Two zero dot products force their determinant times each pin coordinate to vanish. -/
theorem nonassoc_dot_det {K : Type*} [CommRing K] (u v u' v' x y : K)
    (h : u*x+v*y=0) (h' : u'*x+v'*y=0) :
    (u*v'-v*u')*x=0 ∧ (u*v'-v*u')*y=0 := by
  constructor
  · linear_combination v'*h-v*h'
  · linear_combination u*h'-u'*h

/-- A nonzero integral projection multiple has an explicit radial cost. -/
theorem nonassoc_projection_cost (u v x y M T ell : ℝ)
    (hM : 0<M) (hn : u^2+v^2=M) (ha : u*x+v*y=T*ell)
    (hl : 1≤ell^2) : T^2≤M*(x^2+y^2) := by
  have h : (u*x+v*y)^2+(u*y-v*x)^2=(u^2+v^2)*(x^2+y^2) := by ring
  rw [ha,hn] at h
  have hle := mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hl)
  nlinarith only [h,hle,sq_nonneg (u*y-v*x)]

end Fleet661
