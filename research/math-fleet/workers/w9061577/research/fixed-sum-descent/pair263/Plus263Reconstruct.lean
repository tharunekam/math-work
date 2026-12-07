import Mathlib

namespace W9061577.Plus263Units

def q (a b c d e s t : ℤ) : ℤ :=
  a*t^4 + b*s*t^3 + c*s^2*t^2 + d*s^3*t + e*s^4

def b6 (a b c d e f g s t : ℤ) : ℤ :=
  a*t^6 + b*s*t^5 + c*s^2*t^4 + d*s^3*t^3 + e*s^4*t^2 + f*s^5*t + g*s^6

def F (n : ℤ) : ℤ := n*(n+1)*(2*n+1)

theorem reconstruct (u a b : ℤ)
    (h : 1578*(2*b)^2 + (u+2*a)^3 - (u+2*a)*u^2 =
      (210768-2*263^3+2*263)*u^3) (hu : u=1) :
    F (131+b) + F (131-b) + F a = 52692 := by
  subst u
  have hm : 4*(F (131+b) + F (131-b) + F a) = 4*52692 := by
    unfold F
    linear_combination h
  omega

def u4 (s t : ℤ) : ℤ := q (-44063) (-1012688) (-143940) (-1570784) (-8986268) s t
def a4 (s t : ℤ) : ℤ := q (-19952300) (7622800) (187991688) (1436558944) (23938768) s t
def b4 (s t : ℤ) : ℤ := b6 (3254331150) (3534667874) (74968195780) (571456048640) (-35058634840) (-534188195144) (-2039242876240) s t

theorem polynomial4 (s t : ℤ) :
    1578*(2*b4 s t)^2 + (u4 s t + 2*a4 s t)^3 -
      (u4 s t + 2*a4 s t)*(u4 s t)^2 =
      (210768-2*263^3+2*263)*(u4 s t)^3 := by
  unfold u4 a4 b4 q b6
  ring

theorem witness4 (s t : ℤ) (hu : u4 s t = 1) :
    F (131+b4 s t) + F (131-b4 s t) + F (a4 s t) = 52692 :=
  reconstruct _ _ _ (polynomial4 s t) hu

def u9 (s t : ℤ) : ℤ := q (1347937) (899612) (-3008190) (-228124) (-597503) s t
def a9 (s t : ℤ) : ℤ := q (-230835500) (22290560) (-500761392) (-103164496) (94188028) s t
def b9 (s t : ℤ) : ℤ := b6 (37659799810) (-433901093534) (-151868154980) (-34744536940) (77670593090) (-184582356766) (-13169779080) s t

theorem polynomial9 (s t : ℤ) :
    1578*(2*b9 s t)^2 + (u9 s t + 2*a9 s t)^3 -
      (u9 s t + 2*a9 s t)*(u9 s t)^2 =
      (210768-2*263^3+2*263)*(u9 s t)^3 := by
  unfold u9 a9 b9 q b6
  ring

theorem witness9 (s t : ℤ) (hu : u9 s t = 1) :
    F (131+b9 s t) + F (131-b9 s t) + F (a9 s t) = 52692 :=
  reconstruct _ _ _ (polynomial9 s t) hu

end W9061577.Plus263Units
