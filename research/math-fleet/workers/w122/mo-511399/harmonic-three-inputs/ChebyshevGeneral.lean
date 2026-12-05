import Init.Data.Int.Lemmas

namespace W122.HarmonicFamily

def value (a b c x : Int) : Int := (1+a*x)*(1+b*x)*(1+c*x)

private theorem factorFromCubic (q k b c x m a : Int) (hn : q ≠ 0)
    (hk : k=x*q) (hB : q+k*b=m) (hC : q+k*c=m*a) :
    1+c*x=(1+b*x)*a := by
  apply Int.eq_of_mul_eq_mul_left hn
  calc
    q*(1+c*x) = q+k*c := by rw [hk]; grind
    _ = m*a := hC
    _ = (q+k*b)*a := by rw [hB]
    _ = q*((1+b*x)*a) := by rw [hk]; grind

theorem fourMarks (n a b c k T z u v w h : Int)
    (hn : 2<n) (hk : 0<k) (hT : n+k*b=T) (hc : n+k*c=T^3-3*T)
    (hu : k=u*(n+2)) (hv : k=v*n) (hw : k=w*(n-2))
    (au : a*u=n*(n-2)) (av : a*v=n^2-4) (aw : a*w=n*(n+2))
    (ah : a*h=T^2+n*T+n^2-4) (ak : a*k=n*(n^2-4))
    (pell : T^2=(n^2-3)*z^2+3) :
    value a b c u=((n-1)*(1+b*u)*(T-1))^2 ∧
    value a b c v=((n^2-3)*z*(1+b*v))^2 ∧
    value a b c w=((n+1)*(1+b*w)*(T+1))^2 ∧
    value a b c h=((1+a*h)*(1+b*h))^2 := by
  have fu : 1+c*u=(1+b*u)*(T-1)^2 :=
    factorFromCubic (n+2) k b c u (T+2) ((T-1)^2) (by omega) hu
      (by omega) (by grind)
  have fv : 1+c*v=(1+b*v)*(T^2-3) :=
    factorFromCubic n k b c v T (T^2-3) (by omega) hv hT (by grind)
  have fw : 1+c*w=(1+b*w)*(T+1)^2 :=
    factorFromCubic (n-2) k b c w (T-2) ((T+1)^2) (by omega) hw
      (by omega) (by grind)
  have key : k*(c-a)=k*(b*(1+a*h)) := by
    calc
      k*(c-a) = T^3-3*T-n-a*k := by grind
      _ = (T-n)*(T^2+n*T+n^2-3) := by rw [ak]; grind
      _ = (k*b)*(1+a*h) := by
        have eq : k*b=T-n := by omega
        rw [ah,eq]
        grind
      _ = k*(b*(1+a*h)) := by grind
  have cf := Int.eq_of_mul_eq_mul_left (by omega : k ≠ 0) key
  have fh : 1+c*h=(1+a*h)*(1+b*h) := by
    have eq : c=a+b*(1+a*h) := by omega
    rw [eq]
    grind
  unfold value
  refine ⟨?_,?_,?_,?_⟩
  · rw [au,fu]
    grind
  · rw [av,fv]
    have eq : T^2-3=(n^2-3)*z^2 := by omega
    rw [eq]
    grind
  · rw [aw,fw]
    grind
  · rw [fh]
    grind

theorem orderedInputs (n a b c k T u v w h : Int)
    (hn : 2<n) (ha : 0<a) (hb : a<b) (hk : 0<k)
    (hT : n+k*b=T) (hc : n+k*c=T^3-3*T)
    (au : a*u=n*(n-2)) (av : a*v=n^2-4) (aw : a*w=n*(n+2))
    (ah : a*h=T^2+n*T+n^2-4) :
    0<a ∧ a<b ∧ b<c ∧ 0<u ∧ u<v ∧ v<w ∧ w<h := by
  have hkb : 0<k*b := Int.mul_pos hk (by omega)
  have ht : n<T := by omega
  have hp : 0<T*(T-2)*(T+2) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have hu : 0<n*(n-2) := Int.mul_pos (by omega) (by omega)
  have hw : 0<n*(T-2) := Int.mul_pos (by omega) (by omega)
  have hh := Int.sq_nonneg (T-3)
  refine ⟨ha,hb,Int.lt_of_mul_lt_mul_left ?_ (by omega : 0≤k),
    Int.lt_of_mul_lt_mul_left ?_ (by omega : 0≤a),
    Int.lt_of_mul_lt_mul_left ?_ (by omega : 0≤a),
    Int.lt_of_mul_lt_mul_left ?_ (by omega : 0≤a),
    Int.lt_of_mul_lt_mul_left ?_ (by omega : 0≤a)⟩
  all_goals grind

#print axioms orderedInputs

#print axioms fourMarks
end W122.HarmonicFamily
