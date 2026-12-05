import Mathlib

/- Exact real linear consequence of the two quartic equations at the four-dimensional cubic
   z*((x+z)^2+y^2+2*t*z). The source coordinates follow the adjacent exact certificate. -/

noncomputable section
namespace MidpointCatalogBridge.CoupledRankFour

abbrev V := Fin 4 → ℝ
abbrev Unknowns := Fin 36 → ℝ

def cubic (x y : V) : V :=
  ![x 0*y 3+x 3*y 0+2*x 3*y 3,
    x 1*y 3+x 3*y 1,
    2*x 3*y 3,
    x 0*y 0+x 1*y 1+2*(x 0*y 3+x 3*y 0+x 2*y 3+x 3*y 2)+3*x 3*y 3]

def normalMap (a : Unknowns) (u : V) : V :=
  ![a 0*u 0 + a 1*u 1 + a 2*u 2 + a 3*u 3,
    a 4*u 0 + a 5*u 1 + a 6*u 2 + a 7*u 3,
    a 8*u 0 + a 9*u 1 + a 10*u 2 + a 11*u 3,
    a 12*u 0 + a 13*u 1 + a 14*u 2 + a 15*u 3]

def derivativeTensor (a : Unknowns) (u v : V) : V :=
  ![a 16*u 0*v 0 + a 17*u 0*v 1 + a 18*u 0*v 2 + a 19*u 0*v 3 + a 17*u 1*v 0 + a 20*u 1*v 1 + a 21*u 1*v 2 + a 22*u 1*v 3 + a 18*u 2*v 0 + a 21*u 2*v 1 + a 23*u 2*v 2 + a 24*u 2*v 3 + a 19*u 3*v 0 + a 22*u 3*v 1 + a 24*u 3*v 2 + a 25*u 3*v 3,
    a 17*u 0*v 0 + a 20*u 0*v 1 + a 21*u 0*v 2 + a 22*u 0*v 3 + a 20*u 1*v 0 + a 26*u 1*v 1 + a 27*u 1*v 2 + a 28*u 1*v 3 + a 21*u 2*v 0 + a 27*u 2*v 1 + a 29*u 2*v 2 + a 30*u 2*v 3 + a 22*u 3*v 0 + a 28*u 3*v 1 + a 30*u 3*v 2 + a 31*u 3*v 3,
    a 18*u 0*v 0 + a 21*u 0*v 1 + a 23*u 0*v 2 + a 24*u 0*v 3 + a 21*u 1*v 0 + a 27*u 1*v 1 + a 29*u 1*v 2 + a 30*u 1*v 3 + a 23*u 2*v 0 + a 29*u 2*v 1 + a 32*u 2*v 2 + a 33*u 2*v 3 + a 24*u 3*v 0 + a 30*u 3*v 1 + a 33*u 3*v 2 + a 34*u 3*v 3,
    a 19*u 0*v 0 + a 22*u 0*v 1 + a 24*u 0*v 2 + a 25*u 0*v 3 + a 22*u 1*v 0 + a 28*u 1*v 1 + a 30*u 1*v 2 + a 31*u 1*v 3 + a 24*u 2*v 0 + a 30*u 2*v 1 + a 33*u 2*v 2 + a 34*u 2*v 3 + a 25*u 3*v 0 + a 31*u 3*v 1 + a 34*u 3*v 2 + a 35*u 3*v 3]

def dot (u v : V) : ℝ := u 0*v 0 + u 1*v 1 + u 2*v 2 + u 3*v 3

def normalEquation (a : Unknowns) (u : V) : ℝ :=
  let F := cubic u u
  5*dot (normalMap a F) F - 4*dot (cubic (normalMap a u) u) F

def activeEquation (a : Unknowns) (u : V) (i : Fin 4) : ℝ :=
  let F := cubic u u
  2*cubic u (derivativeTensor a u u) i - 4*derivativeTensor a u F i +
    4*cubic u (cubic (normalMap a u) u) i + 10*cubic u (normalMap a F) i -
    4*cubic (normalMap a u) F i

private structure Rows (a : Unknowns) : Prop where
  row00 : 20*a 0 + 20*a 2 - 2*a 3 + 20*a 8 + 20*a 10 + 6*a 11 + 30*a 12 + 30*a 14 - 23*a 15 = 0
  row01 : 20*a 0 + 20*a 2 + 38*a 3 + 16*a 11 + 40*a 12 + 40*a 14 + 60*a 15 - 8*a 19 - 8*a 24 - 10*a 25 + 4*a 35 = 0
  row02 : 20*a 4 + 20*a 6 + 22*a 7 - 8*a 22 - 8*a 30 - 10*a 31 = 0
  row03 : 16*a 3 + 16*a 11 + 40*a 12 + 40*a 14 + 60*a 15 - 8*a 24 - 8*a 33 - 12*a 34 + 4*a 35 = 0
  row04 : 40*a 0 + 40*a 2 + 60*a 3 + 40*a 8 + 40*a 10 + 60*a 11 + 60*a 12 + 60*a 14 + 90*a 15 - 4*a 25 - 4*a 34 - 6*a 35 = 0
  row05 : 16*a 14 + 4*a 33 = 0
  row06 : 20*a 0 - 44*a 2 + 6*a 3 + 20*a 8 - 36*a 10 + 14*a 11 + 70*a 12 - 102*a 14 + 73*a 15 = 0
  row07 : 20*a 0 + 12*a 2 + 62*a 3 + 16*a 10 + 16*a 11 + 40*a 12 + 24*a 14 + 124*a 15 - 8*a 18 - 8*a 19 - 6*a 23 - 32*a 24 - 26*a 25 + 4*a 33 + 8*a 34 + 4*a 35 = 0
  row08 : 20*a 4 - 4*a 6 + 46*a 7 - 8*a 21 - 8*a 22 - 6*a 29 - 32*a 30 - 26*a 31 = 0
  row09 : 16*a 2 + 16*a 3 + 16*a 10 + 16*a 11 + 40*a 12 + 24*a 14 + 124*a 15 - 8*a 23 - 8*a 24 - 8*a 32 - 32*a 33 - 20*a 34 + 4*a 35 = 0
  row10 : 40*a 0 + 24*a 2 + 124*a 3 + 40*a 8 + 24*a 10 + 124*a 11 + 100*a 12 + 116*a 14 + 366*a 15 + 4*a 23 - 4*a 25 + 4*a 32 + 10*a 33 - 12*a 34 - 18*a 35 = 0
  row11 : 320*a 0 - 64*a 2 + 32*a 3 + 320*a 8 + 160*a 11 + 800*a 12 - 96*a 14 + 208*a 15 = 0
  row12 : 160*a 0 + 160*a 2 + 400*a 3 + 64*a 10 + 128*a 11 + 320*a 12 + 288*a 14 + 736*a 15 - 32*a 18 - 64*a 19 - 28*a 23 - 128*a 24 - 144*a 25 + 8*a 33 + 32*a 34 + 32*a 35 = 0
  row13 : 160*a 4 + 96*a 6 + 272*a 7 - 32*a 21 - 64*a 22 - 28*a 29 - 128*a 30 - 144*a 31 = 0
  row14 : 64*a 2 + 128*a 3 + 64*a 10 + 128*a 11 + 320*a 12 + 288*a 14 + 736*a 15 - 32*a 23 - 64*a 24 - 32*a 32 - 136*a 33 - 128*a 34 + 32*a 35 = 0
  row15 : 320*a 0 + 288*a 2 + 736*a 3 + 320*a 8 + 288*a 10 + 736*a 11 + 640*a 12 + 656*a 14 + 1632*a 15 + 8*a 23 - 32*a 25 + 8*a 32 + 16*a 33 - 48*a 34 - 96*a 35 = 0
  row16 : -4*a 5 + 5*a 15 = 0
  row17 : -4*a 1 - 8*a 13 - 4*a 22 = 0
  row18 : 10*a 15 - 2*a 28 = 0
  row19 : -8*a 13 - 4*a 30 = 0
  row20 : -8*a 1 + 10*a 7 - 8*a 9 - 8*a 13 + 2*a 26 - 4*a 31 = 0
  row21 : 20*a 0 - 20*a 1 + 20*a 2 + 20*a 4 - 4*a 5 + 20*a 6 + 16*a 7 + 20*a 8 - 12*a 9 + 20*a 10 + 8*a 11 + 40*a 12 - 48*a 13 + 40*a 14 - 8*a 15 = 0
  row22 : 20*a 0 + 24*a 1 + 20*a 2 + 44*a 3 + 8*a 5 + 8*a 7 + 16*a 9 + 16*a 11 + 40*a 12 + 32*a 13 + 40*a 14 + 72*a 15 - 8*a 17 - 8*a 19 - 6*a 20 - 8*a 21 - 20*a 22 - 8*a 24 - 14*a 25 + 4*a 28 + 8*a 31 + 4*a 35 = 0
  row23 : 8*a 1 + 8*a 3 + 20*a 4 + 12*a 5 + 20*a 6 + 32*a 7 + 8*a 9 + 8*a 11 + 20*a 12 + 28*a 13 + 20*a 14 + 48*a 15 - 8*a 20 - 8*a 22 - 6*a 26 - 8*a 27 - 18*a 28 - 8*a 30 - 10*a 31 + 2*a 35 = 0
  row24 : 16*a 1 + 16*a 3 + 8*a 5 + 8*a 7 + 16*a 9 + 16*a 11 + 40*a 12 + 32*a 13 + 40*a 14 + 72*a 15 - 8*a 21 - 8*a 24 - 8*a 27 + 4*a 28 - 8*a 29 - 24*a 30 + 8*a 31 - 8*a 33 - 16*a 34 + 4*a 35 = 0
  row25 : 40*a 0 + 32*a 1 + 40*a 2 + 72*a 3 + 20*a 4 + 28*a 5 + 20*a 6 + 48*a 7 + 40*a 8 + 32*a 9 + 40*a 10 + 72*a 11 + 60*a 12 + 52*a 13 + 60*a 14 + 112*a 15 + 4*a 20 - 4*a 25 + 2*a 26 + 4*a 27 + 2*a 28 - 10*a 31 - 4*a 34 - 10*a 35 = 0
  row26 : 320*a 0 - 112*a 1 + 320*a 2 - 24*a 3 + 160*a 4 - 4*a 5 + 160*a 6 + 92*a 7 + 320*a 8 - 48*a 9 + 320*a 10 + 104*a 11 + 520*a 12 - 324*a 13 + 520*a 14 - 323*a 15 = 0
  row27 : 160*a 0 + 108*a 1 + 160*a 2 + 316*a 3 + 16*a 5 + 32*a 7 + 64*a 9 + 128*a 11 + 320*a 12 + 152*a 13 + 320*a 14 + 504*a 15 - 32*a 17 - 64*a 19 - 12*a 20 - 32*a 21 - 68*a 22 - 64*a 24 - 88*a 25 + 8*a 28 + 32*a 31 + 32*a 35 = 0
  row28 : 16*a 1 + 32*a 3 + 160*a 4 + 48*a 5 + 160*a 6 + 196*a 7 + 16*a 9 + 32*a 11 + 80*a 12 + 56*a 13 + 80*a 14 + 162*a 15 - 32*a 20 - 64*a 22 - 12*a 26 - 32*a 27 - 66*a 28 - 64*a 30 - 80*a 31 + 8*a 35 = 0
  row29 : 64*a 1 + 128*a 3 + 16*a 5 + 32*a 7 + 64*a 9 + 128*a 11 + 320*a 12 + 152*a 13 + 320*a 14 + 504*a 15 - 32*a 21 - 64*a 24 - 16*a 27 + 8*a 28 - 32*a 29 - 84*a 30 + 32*a 31 - 64*a 33 - 104*a 34 + 32*a 35 = 0
  row30 : 320*a 0 + 152*a 1 + 320*a 2 + 504*a 3 + 80*a 4 + 56*a 5 + 80*a 6 + 162*a 7 + 320*a 8 + 152*a 9 + 320*a 10 + 504*a 11 + 480*a 12 + 232*a 13 + 480*a 14 + 764*a 15 + 8*a 20 - 32*a 25 + 2*a 26 + 8*a 27 + 4*a 28 - 28*a 31 - 32*a 34 - 56*a 35 = 0
  row31 : 1620*a 0 - 348*a 1 + 1620*a 2 - 144*a 3 + 540*a 4 - 4*a 5 + 540*a 6 + 288*a 7 + 1620*a 8 - 132*a 9 + 1620*a 10 + 504*a 11 + 2520*a 12 - 1056*a 13 + 2520*a 14 - 1768*a 15 = 0
  row32 : -4*a 5 - 4*a 6 - 8*a 13 - 8*a 14 + 5*a 15 = 0
  row33 : -4*a 1 - 4*a 2 - 8*a 13 - 8*a 14 - 4*a 22 - 4*a 24 = 0
  row34 : -4*a 0 - 8*a 12 + 5*a 15 = 0
  row35 : 10*a 3 - 8*a 8 + 8*a 12 + 20*a 15 + 2*a 16 + 4*a 19 - 4*a 25 = 0

private theorem check0 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    20*a 0 + 20*a 2 - 2*a 3 + 20*a 8 + 20*a 10 + 6*a 11 + 30*a 12 + 30*a 14 - 23*a 15 = 0 := by
  have eqn := h (![0,0,0,1] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check1 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    20*a 0 + 20*a 2 + 38*a 3 + 16*a 11 + 40*a 12 + 40*a 14 + 60*a 15 - 8*a 19 - 8*a 24 - 10*a 25 + 4*a 35 = 0 := by
  have eqn := h (![0,0,0,1] : V) 0
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check2 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    20*a 4 + 20*a 6 + 22*a 7 - 8*a 22 - 8*a 30 - 10*a 31 = 0 := by
  have eqn := h (![0,0,0,1] : V) 1
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check3 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    16*a 3 + 16*a 11 + 40*a 12 + 40*a 14 + 60*a 15 - 8*a 24 - 8*a 33 - 12*a 34 + 4*a 35 = 0 := by
  have eqn := h (![0,0,0,1] : V) 2
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check4 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    40*a 0 + 40*a 2 + 60*a 3 + 40*a 8 + 40*a 10 + 60*a 11 + 60*a 12 + 60*a 14 + 90*a 15 - 4*a 25 - 4*a 34 - 6*a 35 = 0 := by
  have eqn := h (![0,0,0,1] : V) 3
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check5 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    16*a 14 + 4*a 33 = 0 := by
  have eqn := h (![0,0,1,0] : V) 3
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check6 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    20*a 0 - 44*a 2 + 6*a 3 + 20*a 8 - 36*a 10 + 14*a 11 + 70*a 12 - 102*a 14 + 73*a 15 = 0 := by
  have eqn := h (![0,0,1,1] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check7 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    20*a 0 + 12*a 2 + 62*a 3 + 16*a 10 + 16*a 11 + 40*a 12 + 24*a 14 + 124*a 15 - 8*a 18 - 8*a 19 - 6*a 23 - 32*a 24 - 26*a 25 + 4*a 33 + 8*a 34 + 4*a 35 = 0 := by
  have eqn := h (![0,0,1,1] : V) 0
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check8 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    20*a 4 - 4*a 6 + 46*a 7 - 8*a 21 - 8*a 22 - 6*a 29 - 32*a 30 - 26*a 31 = 0 := by
  have eqn := h (![0,0,1,1] : V) 1
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check9 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    16*a 2 + 16*a 3 + 16*a 10 + 16*a 11 + 40*a 12 + 24*a 14 + 124*a 15 - 8*a 23 - 8*a 24 - 8*a 32 - 32*a 33 - 20*a 34 + 4*a 35 = 0 := by
  have eqn := h (![0,0,1,1] : V) 2
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check10 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    40*a 0 + 24*a 2 + 124*a 3 + 40*a 8 + 24*a 10 + 124*a 11 + 100*a 12 + 116*a 14 + 366*a 15 + 4*a 23 - 4*a 25 + 4*a 32 + 10*a 33 - 12*a 34 - 18*a 35 = 0 := by
  have eqn := h (![0,0,1,1] : V) 3
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check11 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    320*a 0 - 64*a 2 + 32*a 3 + 320*a 8 + 160*a 11 + 800*a 12 - 96*a 14 + 208*a 15 = 0 := by
  have eqn := h (![0,0,1,2] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check12 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    160*a 0 + 160*a 2 + 400*a 3 + 64*a 10 + 128*a 11 + 320*a 12 + 288*a 14 + 736*a 15 - 32*a 18 - 64*a 19 - 28*a 23 - 128*a 24 - 144*a 25 + 8*a 33 + 32*a 34 + 32*a 35 = 0 := by
  have eqn := h (![0,0,1,2] : V) 0
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check13 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    160*a 4 + 96*a 6 + 272*a 7 - 32*a 21 - 64*a 22 - 28*a 29 - 128*a 30 - 144*a 31 = 0 := by
  have eqn := h (![0,0,1,2] : V) 1
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check14 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    64*a 2 + 128*a 3 + 64*a 10 + 128*a 11 + 320*a 12 + 288*a 14 + 736*a 15 - 32*a 23 - 64*a 24 - 32*a 32 - 136*a 33 - 128*a 34 + 32*a 35 = 0 := by
  have eqn := h (![0,0,1,2] : V) 2
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check15 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    320*a 0 + 288*a 2 + 736*a 3 + 320*a 8 + 288*a 10 + 736*a 11 + 640*a 12 + 656*a 14 + 1632*a 15 + 8*a 23 - 32*a 25 + 8*a 32 + 16*a 33 - 48*a 34 - 96*a 35 = 0 := by
  have eqn := h (![0,0,1,2] : V) 3
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check16 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    -4*a 5 + 5*a 15 = 0 := by
  have eqn := h (![0,1,0,0] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check17 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    -4*a 1 - 8*a 13 - 4*a 22 = 0 := by
  have eqn := h (![0,1,0,0] : V) 0
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check18 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    10*a 15 - 2*a 28 = 0 := by
  have eqn := h (![0,1,0,0] : V) 1
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check19 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    -8*a 13 - 4*a 30 = 0 := by
  have eqn := h (![0,1,0,0] : V) 2
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check20 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    -8*a 1 + 10*a 7 - 8*a 9 - 8*a 13 + 2*a 26 - 4*a 31 = 0 := by
  have eqn := h (![0,1,0,0] : V) 3
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check21 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    20*a 0 - 20*a 1 + 20*a 2 + 20*a 4 - 4*a 5 + 20*a 6 + 16*a 7 + 20*a 8 - 12*a 9 + 20*a 10 + 8*a 11 + 40*a 12 - 48*a 13 + 40*a 14 - 8*a 15 = 0 := by
  have eqn := h (![0,1,0,1] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check22 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    20*a 0 + 24*a 1 + 20*a 2 + 44*a 3 + 8*a 5 + 8*a 7 + 16*a 9 + 16*a 11 + 40*a 12 + 32*a 13 + 40*a 14 + 72*a 15 - 8*a 17 - 8*a 19 - 6*a 20 - 8*a 21 - 20*a 22 - 8*a 24 - 14*a 25 + 4*a 28 + 8*a 31 + 4*a 35 = 0 := by
  have eqn := h (![0,1,0,1] : V) 0
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check23 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    8*a 1 + 8*a 3 + 20*a 4 + 12*a 5 + 20*a 6 + 32*a 7 + 8*a 9 + 8*a 11 + 20*a 12 + 28*a 13 + 20*a 14 + 48*a 15 - 8*a 20 - 8*a 22 - 6*a 26 - 8*a 27 - 18*a 28 - 8*a 30 - 10*a 31 + 2*a 35 = 0 := by
  have eqn := h (![0,1,0,1] : V) 1
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check24 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    16*a 1 + 16*a 3 + 8*a 5 + 8*a 7 + 16*a 9 + 16*a 11 + 40*a 12 + 32*a 13 + 40*a 14 + 72*a 15 - 8*a 21 - 8*a 24 - 8*a 27 + 4*a 28 - 8*a 29 - 24*a 30 + 8*a 31 - 8*a 33 - 16*a 34 + 4*a 35 = 0 := by
  have eqn := h (![0,1,0,1] : V) 2
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check25 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    40*a 0 + 32*a 1 + 40*a 2 + 72*a 3 + 20*a 4 + 28*a 5 + 20*a 6 + 48*a 7 + 40*a 8 + 32*a 9 + 40*a 10 + 72*a 11 + 60*a 12 + 52*a 13 + 60*a 14 + 112*a 15 + 4*a 20 - 4*a 25 + 2*a 26 + 4*a 27 + 2*a 28 - 10*a 31 - 4*a 34 - 10*a 35 = 0 := by
  have eqn := h (![0,1,0,1] : V) 3
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check26 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    320*a 0 - 112*a 1 + 320*a 2 - 24*a 3 + 160*a 4 - 4*a 5 + 160*a 6 + 92*a 7 + 320*a 8 - 48*a 9 + 320*a 10 + 104*a 11 + 520*a 12 - 324*a 13 + 520*a 14 - 323*a 15 = 0 := by
  have eqn := h (![0,1,0,2] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check27 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    160*a 0 + 108*a 1 + 160*a 2 + 316*a 3 + 16*a 5 + 32*a 7 + 64*a 9 + 128*a 11 + 320*a 12 + 152*a 13 + 320*a 14 + 504*a 15 - 32*a 17 - 64*a 19 - 12*a 20 - 32*a 21 - 68*a 22 - 64*a 24 - 88*a 25 + 8*a 28 + 32*a 31 + 32*a 35 = 0 := by
  have eqn := h (![0,1,0,2] : V) 0
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check28 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    16*a 1 + 32*a 3 + 160*a 4 + 48*a 5 + 160*a 6 + 196*a 7 + 16*a 9 + 32*a 11 + 80*a 12 + 56*a 13 + 80*a 14 + 162*a 15 - 32*a 20 - 64*a 22 - 12*a 26 - 32*a 27 - 66*a 28 - 64*a 30 - 80*a 31 + 8*a 35 = 0 := by
  have eqn := h (![0,1,0,2] : V) 1
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check29 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    64*a 1 + 128*a 3 + 16*a 5 + 32*a 7 + 64*a 9 + 128*a 11 + 320*a 12 + 152*a 13 + 320*a 14 + 504*a 15 - 32*a 21 - 64*a 24 - 16*a 27 + 8*a 28 - 32*a 29 - 84*a 30 + 32*a 31 - 64*a 33 - 104*a 34 + 32*a 35 = 0 := by
  have eqn := h (![0,1,0,2] : V) 2
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check30 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    320*a 0 + 152*a 1 + 320*a 2 + 504*a 3 + 80*a 4 + 56*a 5 + 80*a 6 + 162*a 7 + 320*a 8 + 152*a 9 + 320*a 10 + 504*a 11 + 480*a 12 + 232*a 13 + 480*a 14 + 764*a 15 + 8*a 20 - 32*a 25 + 2*a 26 + 8*a 27 + 4*a 28 - 28*a 31 - 32*a 34 - 56*a 35 = 0 := by
  have eqn := h (![0,1,0,2] : V) 3
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check31 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    1620*a 0 - 348*a 1 + 1620*a 2 - 144*a 3 + 540*a 4 - 4*a 5 + 540*a 6 + 288*a 7 + 1620*a 8 - 132*a 9 + 1620*a 10 + 504*a 11 + 2520*a 12 - 1056*a 13 + 2520*a 14 - 1768*a 15 = 0 := by
  have eqn := h (![0,1,0,3] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check32 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    -4*a 5 - 4*a 6 - 8*a 13 - 8*a 14 + 5*a 15 = 0 := by
  have eqn := h (![0,1,1,0] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check33 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    -4*a 1 - 4*a 2 - 8*a 13 - 8*a 14 - 4*a 22 - 4*a 24 = 0 := by
  have eqn := h (![0,1,1,0] : V) 0
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check34 (a : Unknowns) (h : ∀ u : V, normalEquation a u = 0) :
    -4*a 0 - 8*a 12 + 5*a 15 = 0 := by
  have eqn := h (![1,0,0,0] : V)
  norm_num [normalEquation, dot, normalMap, cubic] at eqn
  linear_combination eqn

private theorem check35 (a : Unknowns) (h : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) :
    10*a 3 - 8*a 8 + 8*a 12 + 20*a 15 + 2*a 16 + 4*a 19 - 4*a 25 = 0 := by
  have eqn := h (![1,0,0,0] : V) 3
  norm_num [activeEquation, derivativeTensor, normalMap, cubic] at eqn
  linear_combination eqn

private theorem coord0 {a : Unknowns} (h : Rows a) : a 0 = 0 := by
  have scaled : (-27200 : ℝ) * a 0 = 0 := by
    linear_combination 103360*h.row00 + 21168*h.row02 - 2992*h.row03 - 37584*h.row04 - 2690*h.row05 + 816*h.row06 - 2176*h.row09 - 2576*h.row10 - 153*h.row11 + 595*h.row14 + 1492*h.row15 - 110704*h.row16 - 816*h.row17 + 38808*h.row18 + 21168*h.row20 - 23120*h.row21 + 7056*h.row23 - 28224*h.row25 + 18496*h.row26 - 3528*h.row28 + 7056*h.row30 - 4624*h.row31 + 816*h.row33 + 6800*h.row34
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord1 {a : Unknowns} (h : Rows a) : a 1 = 0 := by
  have scaled : (-24816 : ℝ) * a 1 = 0 := by
    linear_combination 63144*h.row00 + 9402*h.row02 - 2136*h.row03 + 4014*h.row04 + 1602*h.row05 + 1068*h.row08 + 1068*h.row09 - 534*h.row13 - 267*h.row14 + 20858*h.row16 + 1764*h.row17 - 5310*h.row18 - 906*h.row19 + 9951*h.row20 - 37122*h.row21 + 7080*h.row23 - 1068*h.row24 + 1338*h.row25 + 18006*h.row26 - 1770*h.row28 + 534*h.row29 - 669*h.row30 - 3878*h.row31 + 2136*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord2 {a : Unknowns} (h : Rows a) : a 2 = 0 := by
  have scaled : (-4352 : ℝ) * a 2 = 0 := by
    linear_combination -26384*h.row00 - 2688*h.row02 - 1292*h.row03 + 4928*h.row04 - 2162*h.row05 - 1360*h.row06 - 1292*h.row09 + 448*h.row10 + 238*h.row11 + 323*h.row14 - 224*h.row15 + 13056*h.row16 - 4928*h.row18 - 2688*h.row20 + 5440*h.row21 - 896*h.row23 + 3584*h.row25 - 4352*h.row26 + 448*h.row28 - 896*h.row30 + 1088*h.row31
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord3 {a : Unknowns} (h : Rows a) : a 3 = 0 := by
  have scaled : (65280 : ℝ) * a 3 = 0 := by
    linear_combination 770576*h.row00 - 13056*h.row01 + 45312*h.row02 - 612*h.row03 - 75184*h.row04 + 17750*h.row05 + 14960*h.row06 + 23324*h.row09 + 8496*h.row10 - 2788*h.row11 - 4981*h.row14 - 848*h.row15 - 279616*h.row16 - 4896*h.row17 + 50432*h.row18 + 7344*h.row19 + 60000*h.row20 - 171360*h.row21 - 13056*h.row22 + 15104*h.row23 - 9792*h.row24 - 80000*h.row25 + 137088*h.row26 + 3264*h.row27 - 7552*h.row28 + 2448*h.row29 + 20000*h.row30 - 34272*h.row31 + 14688*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord4 {a : Unknowns} (h : Rows a) : a 4 = 0 := by
  have scaled : (-413600 : ℝ) * a 4 = 0 := by
    linear_combination -556272*h.row00 - 114008*h.row02 - 20404*h.row03 - 51144*h.row04 - 101022*h.row05 - 15648*h.row08 - 67348*h.row09 + 7824*h.row13 + 16837*h.row14 - 66716*h.row16 + 37728*h.row17 + 36150*h.row18 + 76848*h.row19 - 63776*h.row20 + 325296*h.row21 - 48200*h.row23 + 15648*h.row24 - 17048*h.row25 - 157932*h.row26 + 12050*h.row28 - 7824*h.row29 + 8524*h.row30 + 34048*h.row31 - 134696*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord5 {a : Unknowns} (h : Rows a) : a 5 = 0 := by
  have scaled : (272 : ℝ) * a 5 = 0 := by
    linear_combination -60*h.row02 + 110*h.row04 - 5*h.row05 + 10*h.row10 - 5*h.row15 + 272*h.row16 - 110*h.row18 - 60*h.row20 - 20*h.row23 + 80*h.row25 + 10*h.row28 - 20*h.row30
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord6 {a : Unknowns} (h : Rows a) : a 6 = 0 := by
  have scaled : (82720 : ℝ) * a 6 = 0 := by
    linear_combination -103104*h.row00 - 18856*h.row02 - 5428*h.row03 - 7488*h.row04 - 19194*h.row05 - 2456*h.row08 - 12796*h.row09 + 1228*h.row13 + 3199*h.row14 - 7992*h.row16 + 2496*h.row17 + 7680*h.row18 + 8636*h.row19 - 14112*h.row20 + 54672*h.row21 - 10240*h.row23 + 2456*h.row24 - 2496*h.row25 - 27024*h.row26 + 2560*h.row28 - 1228*h.row29 + 1248*h.row30 + 5936*h.row31 - 25592*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord7 {a : Unknowns} (h : Rows a) : a 7 = 0 := by
  have scaled : (248160 : ℝ) * a 7 = 0 := by
    linear_combination -168768*h.row00 - 7932*h.row02 + 1224*h.row03 - 16416*h.row04 - 918*h.row05 - 612*h.row08 - 612*h.row09 + 306*h.row13 + 153*h.row14 - 54904*h.row16 + 5472*h.row17 + 2520*h.row18 + 7002*h.row19 - 2304*h.row20 + 91224*h.row21 - 3360*h.row23 + 612*h.row24 - 5472*h.row25 - 44928*h.row26 + 840*h.row28 - 306*h.row29 + 2736*h.row30 + 9832*h.row31 - 1224*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord8 {a : Unknowns} (h : Rows a) : a 8 = 0 := by
  have scaled : (326400 : ℝ) * a 8 = 0 := by
    linear_combination 2279632*h.row00 - 26112*h.row01 + 278400*h.row02 + 39372*h.row03 - 479936*h.row04 + 112450*h.row05 + 60112*h.row06 + 97036*h.row09 - 2880*h.row10 - 9962*h.row11 - 21947*h.row14 + 10688*h.row15 - 1561280*h.row16 - 19584*h.row17 + 445120*h.row18 + 14688*h.row19 + 307776*h.row20 - 497760*h.row21 - 26112*h.row22 + 92800*h.row23 - 19584*h.row24 - 410368*h.row25 + 398208*h.row26 + 6528*h.row27 - 46400*h.row28 + 4896*h.row29 + 102592*h.row30 - 99552*h.row31 + 39168*h.row33 + 81600*h.row34
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord9 {a : Unknowns} (h : Rows a) : a 9 = 0 := by
  have scaled : (-124080 : ℝ) * a 9 = 0 := by
    linear_combination -248832*h.row00 - 26358*h.row02 + 5616*h.row03 - 6894*h.row04 - 4212*h.row05 - 2808*h.row08 - 2808*h.row09 + 1404*h.row13 + 702*h.row14 - 85256*h.row16 - 13212*h.row17 + 18405*h.row18 - 6192*h.row19 - 35661*h.row20 + 146676*h.row21 - 24540*h.row23 + 2808*h.row24 - 2298*h.row25 - 71112*h.row26 + 6135*h.row28 - 1404*h.row29 + 1149*h.row30 + 15308*h.row31 - 5616*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord10 {a : Unknowns} (h : Rows a) : a 10 = 0 := by
  have scaled : (2176 : ℝ) * a 10 = 0 := by
    linear_combination -13328*h.row00 - 1920*h.row02 - 1156*h.row03 + 3520*h.row04 - 1894*h.row05 - 816*h.row06 - 1156*h.row09 + 320*h.row10 + 136*h.row11 + 289*h.row14 - 160*h.row15 + 9792*h.row16 - 3520*h.row18 - 1920*h.row20 + 2720*h.row21 - 640*h.row23 + 2560*h.row25 - 2176*h.row26 + 320*h.row28 - 640*h.row30 + 544*h.row31
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord11 {a : Unknowns} (h : Rows a) : a 11 = 0 := by
  have scaled : (65280 : ℝ) * a 11 = 0 := by
    linear_combination -1031696*h.row00 + 13056*h.row01 - 78720*h.row02 - 1836*h.row03 + 129088*h.row04 - 24410*h.row05 - 19856*h.row06 - 30668*h.row09 - 8640*h.row10 + 3706*h.row11 + 6511*h.row14 - 304*h.row15 + 446080*h.row16 + 9792*h.row17 - 111680*h.row18 - 7344*h.row19 - 93408*h.row20 + 228480*h.row21 + 13056*h.row22 - 26240*h.row23 + 9792*h.row24 + 124544*h.row25 - 182784*h.row26 - 3264*h.row27 + 13120*h.row28 - 2448*h.row29 - 31136*h.row30 + 45696*h.row31 - 19584*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord12 {a : Unknowns} (h : Rows a) : a 12 = 0 := by
  have scaled : (54400 : ℝ) * a 12 = 0 := by
    linear_combination 103360*h.row00 + 15168*h.row02 - 2992*h.row03 - 26584*h.row04 - 3190*h.row05 + 816*h.row06 - 2176*h.row09 - 1576*h.row10 - 153*h.row11 + 595*h.row14 + 992*h.row15 - 76704*h.row16 - 816*h.row17 + 27808*h.row18 + 15168*h.row20 - 23120*h.row21 + 5056*h.row23 - 20224*h.row25 + 18496*h.row26 - 2528*h.row28 + 5056*h.row30 - 4624*h.row31 + 816*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord13 {a : Unknowns} (h : Rows a) : a 13 = 0 := by
  have scaled : (-82720 : ℝ) * a 13 = 0 := by
    linear_combination -51552*h.row00 - 9428*h.row02 + 2456*h.row03 - 3744*h.row04 - 1842*h.row05 - 1228*h.row08 - 1228*h.row09 + 614*h.row13 + 307*h.row14 - 14336*h.row16 + 1248*h.row17 + 3840*h.row18 + 4318*h.row19 - 7056*h.row20 + 27336*h.row21 - 5120*h.row23 + 1228*h.row24 - 1248*h.row25 - 13512*h.row26 + 1280*h.row28 - 614*h.row29 + 624*h.row30 + 2968*h.row31 - 2456*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord14 {a : Unknowns} (h : Rows a) : a 14 = 0 := by
  have scaled : (-64 : ℝ) * a 14 = 0 := by
    linear_combination -4*h.row03 - 6*h.row05 - 4*h.row09 + h.row14
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord15 {a : Unknowns} (h : Rows a) : a 15 = 0 := by
  have scaled : (-68 : ℝ) * a 15 = 0 := by
    linear_combination 12*h.row02 - 22*h.row04 + h.row05 - 2*h.row10 + h.row15 - 68*h.row16 + 22*h.row18 + 12*h.row20 + 4*h.row23 - 16*h.row25 - 2*h.row28 + 4*h.row30
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord16 {a : Unknowns} (h : Rows a) : a 16 = 0 := by
  have scaled : (652800 : ℝ) * a 16 = 0 := by
    linear_combination -9959824*h.row00 - 1024896*h.row01 - 1144704*h.row02 - 2679948*h.row03 + 349664*h.row04 - 2392330*h.row05 - 663952*h.row06 - 895084*h.row09 + 974688*h.row10 + 110738*h.row11 + 291839*h.row14 - 215072*h.row15 - 2672128*h.row16 + 518976*h.row17 - 5068864*h.row18 + 668304*h.row19 + 191904*h.row20 + 2105280*h.row21 - 1188096*h.row22 - 381568*h.row23 - 891072*h.row24 - 255872*h.row25 - 1684224*h.row26 + 297024*h.row27 + 190784*h.row28 + 222768*h.row29 + 63968*h.row30 + 421056*h.row31 + 372096*h.row33 + 1468800*h.row34 + 326400*h.row35
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord17 {a : Unknowns} (h : Rows a) : a 17 = 0 := by
  have scaled : (248160 : ℝ) * a 17 = 0 := by
    linear_combination -7313688*h.row00 + 93060*h.row01 - 1014282*h.row02 - 23316*h.row03 - 511146*h.row04 - 610668*h.row05 + 89208*h.row08 - 407112*h.row09 + 17436*h.row13 + 101778*h.row14 - 1652974*h.row16 + 170382*h.row17 + 566010*h.row18 - 176718*h.row19 - 1046829*h.row20 + 4005534*h.row21 + 31020*h.row22 - 754680*h.row23 + 127932*h.row24 - 170382*h.row25 - 1967898*h.row26 - 15510*h.row27 + 188670*h.row28 - 63966*h.row29 + 85191*h.row30 + 429562*h.row31 - 814224*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord18 {a : Unknowns} (h : Rows a) : a 18 = 0 := by
  have scaled : (-13056 : ℝ) * a 18 = 0 := by
    linear_combination 117776*h.row00 - 4896*h.row01 - 5376*h.row02 - 12036*h.row03 - 6736*h.row04 - 6466*h.row05 + 5168*h.row06 + 11424*h.row07 + 5372*h.row09 + 8784*h.row10 - 952*h.row11 - 2448*h.row12 - 697*h.row14 - 1808*h.row15 - 51136*h.row16 + 34272*h.row17 - 42496*h.row18 + 7344*h.row19 + 9312*h.row20 - 24480*h.row21 - 13056*h.row22 - 1792*h.row23 - 9792*h.row24 - 12416*h.row25 + 19584*h.row26 + 3264*h.row27 + 896*h.row28 + 2448*h.row29 + 3104*h.row30 - 4896*h.row31 - 24480*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord19 {a : Unknowns} (h : Rows a) : a 19 = 0 := by
  have scaled : (261120 : ℝ) * a 19 = 0 := by
    linear_combination 2731696*h.row00 + 84864*h.row01 + 48000*h.row02 + 501636*h.row03 + 79552*h.row04 + 577750*h.row05 + 202096*h.row06 + 296548*h.row09 - 111360*h.row10 - 33626*h.row11 - 82841*h.row14 + 20864*h.row15 + 772480*h.row16 - 58752*h.row17 + 381760*h.row18 - 66096*h.row19 - 84192*h.row20 - 554880*h.row21 + 117504*h.row22 + 16000*h.row23 + 88128*h.row24 + 112256*h.row25 + 443904*h.row26 - 29376*h.row27 - 8000*h.row28 - 22032*h.row29 - 28064*h.row30 - 110976*h.row31 - 29376*h.row33 - 163200*h.row34
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord20 {a : Unknowns} (h : Rows a) : a 20 = 0 := by
  have scaled : (-13056 : ℝ) * a 20 = 0 := by
    linear_combination 38896*h.row00 - 1536*h.row02 - 4284*h.row03 - 3440*h.row04 - 638*h.row05 + 1360*h.row06 + 1156*h.row09 + 2160*h.row10 - 272*h.row11 - 119*h.row14 - 400*h.row15 - 14144*h.row16 - 1632*h.row17 - 9344*h.row18 + 2448*h.row19 + 3360*h.row20 - 8160*h.row21 - 512*h.row23 - 3264*h.row24 - 4480*h.row25 + 6528*h.row26 + 256*h.row28 + 816*h.row29 + 1120*h.row30 - 1632*h.row31 + 1632*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord21 {a : Unknowns} (h : Rows a) : a 21 = 0 := by
  have scaled : (-124080 : ℝ) * a 21 = 0 := by
    linear_combination -2863296*h.row00 - 422964*h.row02 - 20682*h.row03 - 193392*h.row04 - 298566*h.row05 + 49116*h.row08 - 199044*h.row09 + 6462*h.row13 + 49761*h.row14 - 530528*h.row16 + 64464*h.row17 + 217440*h.row18 - 66081*h.row19 - 402648*h.row20 + 1512228*h.row21 - 289920*h.row23 + 59454*h.row24 - 64464*h.row25 - 748056*h.row26 + 72480*h.row28 - 29727*h.row29 + 32232*h.row30 + 164444*h.row31 - 398088*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord22 {a : Unknowns} (h : Rows a) : a 22 = 0 := by
  have scaled : (-124080 : ℝ) * a 22 = 0 := by
    linear_combination -161064*h.row00 - 18726*h.row02 + 3312*h.row03 - 8838*h.row04 - 2484*h.row05 - 1656*h.row08 - 1656*h.row09 + 828*h.row13 + 414*h.row14 - 61282*h.row16 + 18456*h.row17 + 15030*h.row18 - 8424*h.row19 - 28587*h.row20 + 103602*h.row21 - 20040*h.row23 + 1656*h.row24 - 2946*h.row25 - 49494*h.row26 + 5010*h.row28 - 828*h.row29 + 1473*h.row30 + 10486*h.row31 - 3312*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord23 {a : Unknowns} (h : Rows a) : a 23 = 0 := by
  have scaled : (4 : ℝ) * a 23 = 0 := by
    linear_combination 4*h.row01 - 2*h.row05 + 4*h.row07 - h.row12 + 8*h.row17 - 8*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord24 {a : Unknowns} (h : Rows a) : a 24 = 0 := by
  have scaled : (-4352 : ℝ) * a 24 = 0 := by
    linear_combination 26384*h.row00 + 2688*h.row02 + 1836*h.row03 - 4928*h.row04 + 2978*h.row05 + 1360*h.row06 + 1836*h.row09 - 448*h.row10 - 238*h.row11 - 459*h.row14 + 224*h.row15 - 13056*h.row16 - 1088*h.row17 + 4928*h.row18 + 2688*h.row20 - 5440*h.row21 + 896*h.row23 - 3584*h.row25 + 4352*h.row26 - 448*h.row28 + 896*h.row30 - 1088*h.row31 + 1088*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord25 {a : Unknowns} (h : Rows a) : a 25 = 0 := by
  have scaled : (10880 : ℝ) * a 25 = 0 := by
    linear_combination 241264*h.row00 - 8704*h.row01 - 10752*h.row02 - 5508*h.row03 + 13864*h.row04 + 1960*h.row05 + 5440*h.row06 + 7276*h.row09 + 8184*h.row10 - 1037*h.row11 - 1394*h.row14 - 2392*h.row15 + 21216*h.row16 + 816*h.row17 - 41472*h.row18 + 4896*h.row19 - 960*h.row20 - 53040*h.row21 - 8704*h.row22 - 3584*h.row23 - 6528*h.row24 + 1280*h.row25 + 42432*h.row26 + 2176*h.row27 + 1792*h.row28 + 1632*h.row29 - 320*h.row30 - 10608*h.row31 + 5712*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord26 {a : Unknowns} (h : Rows a) : a 26 = 0 := by
  have scaled : (-16544 : ℝ) * a 26 = 0 := by
    linear_combination -17472*h.row00 + 1268*h.row02 + 1256*h.row03 + 672*h.row04 - 942*h.row05 - 628*h.row08 - 628*h.row09 + 314*h.row13 + 157*h.row14 - 3896*h.row16 - 224*h.row17 - 2280*h.row18 + 1346*h.row19 - 3824*h.row20 + 8456*h.row21 + 3040*h.row23 + 628*h.row24 + 224*h.row25 - 4256*h.row26 - 760*h.row28 - 314*h.row29 - 112*h.row30 + 952*h.row31 - 1256*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord27 {a : Unknowns} (h : Rows a) : a 27 = 0 := by
  have scaled : (13056 : ℝ) * a 27 = 0 := by
    linear_combination -272*h.row00 - 960*h.row02 - 5100*h.row03 + 2848*h.row04 - 2426*h.row05 - 272*h.row06 - 1292*h.row09 + 1248*h.row10 + 34*h.row11 + 391*h.row14 - 352*h.row15 + 2176*h.row16 - 5024*h.row18 + 2448*h.row19 - 960*h.row20 - 320*h.row23 - 3264*h.row24 + 1280*h.row25 + 160*h.row28 + 816*h.row29 - 320*h.row30
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord28 {a : Unknowns} (h : Rows a) : a 28 = 0 := by
  have scaled : (68 : ℝ) * a 28 = 0 := by
    linear_combination -60*h.row02 + 110*h.row04 - 5*h.row05 + 10*h.row10 - 5*h.row15 + 340*h.row16 - 144*h.row18 - 60*h.row20 - 20*h.row23 + 80*h.row25 + 10*h.row28 - 20*h.row30
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord29 {a : Unknowns} (h : Rows a) : a 29 = 0 := by
  have scaled : (10340 : ℝ) * a 29 = 0 := by
    linear_combination -206208*h.row00 - 27372*h.row02 - 516*h.row03 - 14976*h.row04 - 22878*h.row05 + 5428*h.row08 - 15252*h.row09 - 129*h.row13 + 3813*h.row14 - 36664*h.row16 + 4992*h.row17 + 15360*h.row18 - 3408*h.row19 - 28224*h.row20 + 109344*h.row21 - 20480*h.row23 + 4912*h.row24 - 4992*h.row25 - 54048*h.row26 + 5120*h.row28 - 2456*h.row29 + 2496*h.row30 + 11872*h.row31 - 30504*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord30 {a : Unknowns} (h : Rows a) : a 30 = 0 := by
  have scaled : (41360 : ℝ) * a 30 = 0 := by
    linear_combination -51552*h.row00 - 9428*h.row02 + 2456*h.row03 - 3744*h.row04 - 1842*h.row05 - 1228*h.row08 - 1228*h.row09 + 614*h.row13 + 307*h.row14 - 14336*h.row16 + 1248*h.row17 + 3840*h.row18 - 6022*h.row19 - 7056*h.row20 + 27336*h.row21 - 5120*h.row23 + 1228*h.row24 - 1248*h.row25 - 13512*h.row26 + 1280*h.row28 - 614*h.row29 + 624*h.row30 + 2968*h.row31 - 2456*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord31 {a : Unknowns} (h : Rows a) : a 31 = 0 := by
  have scaled : (-4512 : ℝ) * a 31 = 0 := by
    linear_combination 6048*h.row00 + 60*h.row02 + 216*h.row03 + 288*h.row04 - 162*h.row05 - 108*h.row08 - 108*h.row09 + 54*h.row13 + 27*h.row14 + 2144*h.row16 - 96*h.row17 - 252*h.row18 + 174*h.row19 + 456*h.row20 - 3144*h.row21 + 336*h.row23 + 108*h.row24 + 96*h.row25 + 1560*h.row26 - 84*h.row28 - 54*h.row29 - 48*h.row30 - 344*h.row31 - 216*h.row32
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord32 {a : Unknowns} (h : Rows a) : a 32 = 0 := by
  have scaled : (-816 : ℝ) * a 32 = 0 := by
    linear_combination 136*h.row00 + 816*h.row01 + 192*h.row02 - 488*h.row04 + 322*h.row05 + 136*h.row06 + 816*h.row07 + 136*h.row09 - 168*h.row10 - 17*h.row11 - 204*h.row12 - 17*h.row14 + 50*h.row15 - 1088*h.row16 + 1632*h.row17 + 352*h.row18 + 192*h.row20 + 64*h.row23 - 256*h.row25 - 32*h.row28 + 64*h.row30 - 1632*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord33 {a : Unknowns} (h : Rows a) : a 33 = 0 := by
  have scaled : (16 : ℝ) * a 33 = 0 := by
    linear_combination -4*h.row03 - 2*h.row05 - 4*h.row09 + h.row14
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord34 {a : Unknowns} (h : Rows a) : a 34 = 0 := by
  have scaled : (6528 : ℝ) * a 34 = 0 := by
    linear_combination 272*h.row00 - 11136*h.row02 + 1836*h.row03 + 19328*h.row04 + 1418*h.row05 + 272*h.row06 + 1292*h.row09 + 768*h.row10 - 34*h.row11 - 391*h.row14 - 656*h.row15 + 63104*h.row16 - 20416*h.row18 - 11136*h.row20 - 3712*h.row23 + 14848*h.row25 + 1856*h.row28 - 3712*h.row30
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

private theorem coord35 {a : Unknowns} (h : Rows a) : a 35 = 0 := by
  have scaled : (5440 : ℝ) * a 35 = 0 := by
    linear_combination -81600*h.row00 - 24192*h.row02 - 952*h.row03 + 42856*h.row04 - 3750*h.row05 - 1904*h.row06 - 2856*h.row09 + 2264*h.row10 + 357*h.row11 + 595*h.row14 - 1608*h.row15 + 130016*h.row16 + 1904*h.row17 - 44352*h.row18 - 24192*h.row20 + 17680*h.row21 - 8064*h.row23 + 32256*h.row25 - 14144*h.row26 + 4032*h.row28 - 8064*h.row30 + 3536*h.row31 - 1904*h.row33
  exact (mul_eq_zero.mp scaled).resolve_left (by norm_num)

/-- Every one of the sixteen normal-map and twenty symmetric cubic-derivative coordinates vanishes. -/
theorem coupled_quartic_forces_zero (a : Unknowns)
    (normal : ∀ u : V, normalEquation a u = 0)
    (active : ∀ u : V, ∀ i : Fin 4, activeEquation a u i = 0) : a = 0 := by
  have rows : Rows a := ⟨check0 a normal,
    check1 a active,
    check2 a active,
    check3 a active,
    check4 a active,
    check5 a active,
    check6 a normal,
    check7 a active,
    check8 a active,
    check9 a active,
    check10 a active,
    check11 a normal,
    check12 a active,
    check13 a active,
    check14 a active,
    check15 a active,
    check16 a normal,
    check17 a active,
    check18 a active,
    check19 a active,
    check20 a active,
    check21 a normal,
    check22 a active,
    check23 a active,
    check24 a active,
    check25 a active,
    check26 a normal,
    check27 a active,
    check28 a active,
    check29 a active,
    check30 a active,
    check31 a normal,
    check32 a normal,
    check33 a active,
    check34 a normal,
    check35 a active⟩
  funext i
  fin_cases i
  · exact coord0 rows
  · exact coord1 rows
  · exact coord2 rows
  · exact coord3 rows
  · exact coord4 rows
  · exact coord5 rows
  · exact coord6 rows
  · exact coord7 rows
  · exact coord8 rows
  · exact coord9 rows
  · exact coord10 rows
  · exact coord11 rows
  · exact coord12 rows
  · exact coord13 rows
  · exact coord14 rows
  · exact coord15 rows
  · exact coord16 rows
  · exact coord17 rows
  · exact coord18 rows
  · exact coord19 rows
  · exact coord20 rows
  · exact coord21 rows
  · exact coord22 rows
  · exact coord23 rows
  · exact coord24 rows
  · exact coord25 rows
  · exact coord26 rows
  · exact coord27 rows
  · exact coord28 rows
  · exact coord29 rows
  · exact coord30 rows
  · exact coord31 rows
  · exact coord32 rows
  · exact coord33 rows
  · exact coord34 rows
  · exact coord35 rows

end MidpointCatalogBridge.CoupledRankFour
end

#print axioms MidpointCatalogBridge.CoupledRankFour.coupled_quartic_forces_zero
