import Mathlib

namespace W9061577.Minus258

def form {R : Type*} [CommRing R] (a b c d e s t : R) : R :=
  a*t^4+b*s*t^3+c*s^2*t^2+d*s^3*t+e*s^4

def f1 {R : Type*} [CommRing R] (s t : R) : R :=
  form (-145847) (-5996) (43884) (-36224) (728) s t

def f3 {R : Type*} [CommRing R] (s t : R) : R :=
  form (310468) (-780312) (53436) (-720) (-314) s t

def f5 {R : Type*} [CommRing R] (s t : R) : R :=
  form (-5372) (2440) (4428) (179872) (-20122) s t

def f7 {R : Type*} [CommRing R] (s t : R) : R :=
  form (-16060) (-14616) (-84612) (3456) (37934) s t

def unit1 (s t : ℤ) : ℤ :=
  form (-145847) (-5996) (43884) (-36224) (728) s t

theorem transform1 (s t : ℤ) :
    f1 ((1)*s+(0)*t) ((0)*s+(1)*t) = 1*unit1 s t := by
  unfold f1 unit1 form
  ring

def unit3 (s t : ℤ) : ℤ :=
  form (-318143) (-655224) (1758) (-792) (-407) s t

theorem transform3 (s t : ℤ) :
    f3 ((6)*s+(68)*t) ((1)*s+(-3)*t) = 7396*unit3 s t := by
  unfold f3 unit3 form
  ring

def unit5 (s t : ℤ) : ℤ :=
  form (-99079) (43896) (43422) (35832) (-2383) s t

theorem transform5 (s t : ℤ) :
    f5 ((-2)*s+(-8)*t) ((-9)*s+(7)*t) = 7396*unit5 s t := by
  unfold f5 unit5 form
  ring

theorem chart1 (s t : ℤ) :
    f1 (43*s+20*t) t = 1849*form (-84383) (-428452) (-382356) (946688) (1346072) s t := by
  unfold f1 form
  ring

theorem chart3 (s t : ℤ) :
    f3 (43*s+6*t) t = 1849*form (-1628) (-11352) (-27348) (-355008) (-580586) s t := by
  unfold f3 form
  ring

theorem chart5 (s t : ℤ) :
    f5 (43*s+5*t) t = 1849*form (5422) (80840) (-315792) (-9570424) (-37205578) s t := by
  unfold f5 form
  ring

theorem chart7 (s t : ℤ) :
    f7 (43*s+21*t) t = 1849*form (3986918) (32703048) (100506480) (137166216) (70139966) s t := by
  unfold f7 form
  ring

theorem roots43 : ∀ r : ZMod 43,
    (f1 r 1=0 ↔ r=20) ∧ (f3 r 1=0 ↔ r=6) ∧
    (f5 r 1=0 ↔ r=5) ∧ (f7 r 1=0 ↔ r=21) := by decide +kernel

def chars1 : Fin 4 → Fin 4 → ZMod 2 :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

def chars3 : Fin 4 → Fin 4 → ZMod 2 :=
  ![![1, 1, 0, 1], ![1, 1, 1, 1], ![0, 1, 1, 0], ![0, 0, 0, 1]]

def chars5 : Fin 4 → Fin 4 → ZMod 2 :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![1, 1, 1, 0]]

def independent (M : Fin 4 → Fin 4 → ZMod 2) : Prop :=
  ∀ x y z : ZMod 2, ¬∀ i, x*M i 0+y*M i 1+z*M i 2=M i 3

theorem nonprincipal_characters : independent chars1 ∧ independent chars3 ∧ independent chars5 := by
  unfold independent
  decide +kernel

end W9061577.Minus258
