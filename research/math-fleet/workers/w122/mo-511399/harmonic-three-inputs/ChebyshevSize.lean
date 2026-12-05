import Init.Data.Int.Lemmas

namespace W122.HarmonicSize

theorem clearedGap (n a b T z D : Int) (hD : D=n^2-3)
    (hT : a*T=n*(a+b*(n^2-4))) (hP : T^2=D*z^2+3) :
    D*((2*b*D+2*a+b)^2-(2*a*z)^2)=(21*D-12)*b^2-(12*D-24)*a*b := by
  have mult : (a*T)^2=(n*(a+b*(n^2-4)))^2 := congrArg (fun q : Int => q^2) hT
  have hz : a^2*T^2=a^2*(D*z^2+3) := by rw [hP]
  subst D
  grind

theorem sizeBound (a b z D : Int) (hD : 6≤D) (ha : 0<a) (hb : a≤b) (hz : 0≤z)
    (h : D*((2*b*D+2*a+b)^2-(2*a*z)^2)=(21*D-12)*b^2-(12*D-24)*a*b) :
    4*D<21*b := by
  let R := 2*b*D+2*a+b
  let V := 2*a*z
  have bp : 0<b := by omega
  have dp : 0<D := by omega
  have pp : 0<b*b := Int.mul_pos bp bp
  have ab : 0<a*b := Int.mul_pos ha bp
  have bd : 0<b*D := Int.mul_pos bp dp
  have p₁ : 0<(9*D+12)*(b*b) := Int.mul_pos (by omega) pp
  have p₂ : 0≤((12*D-24)*b)*(b-a) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have p₃ : 0<(12*D-24)*(a*b) := Int.mul_pos (by omega) ab
  have p₄ : 0≤a*z := Int.mul_nonneg (by omega) hz
  have hd : 0<D*(R^2-V^2) := by unfold R V; grind
  have hu : D*(R^2-V^2)<D*(21*(b*b)) := by unfold R V; grind
  have g : V^2<R^2 := by
    have z0 : D*0<D*(R^2-V^2) := by omega
    have := Int.lt_of_mul_lt_mul_left z0 (by omega)
    omega
  have nr : 0<R := by unfold R; grind
  have nv : 0≤V := by unfold V; grind
  have less : V<R := by
    by_cases good : V<R
    · exact good
    · have a₁ : 0≤(V-R)*(V+R) := Int.mul_nonneg (by omega) (by omega)
      grind
  have q : 0≤(R-1-V)*(R-1+V) := Int.mul_nonneg (by omega) (by omega)
  have gap : 4*b*D<R^2-V^2 := by unfold R at *; grind
  have hu' := Int.lt_of_mul_lt_mul_left hu (by omega)
  have cmp : b*(4*D)<b*(21*b) := by grind
  exact Int.lt_of_mul_lt_mul_left cmp (by omega)

#print axioms clearedGap
#print axioms sizeBound
end W122.HarmonicSize
