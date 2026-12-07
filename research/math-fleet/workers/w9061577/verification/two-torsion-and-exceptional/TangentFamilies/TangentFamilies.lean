import Mathlib

namespace W9061577.TangentFamilies

def den {R : Type*} [CommRing R] (t : R) : R :=
  (-1521108) + t*((-4462494) + t*((-10990722) + t*(-683901)))

def u1 {R : Type*} [CommRing R] (t : R) : R :=
  (-90938076) + t*((-267439776) + t*((-525245469) + t*(-868247343)))

def u2 {R : Type*} [CommRing R] (t : R) : R :=
  (-18067836) + t*((241880190) + t*((524608608) + t*(868162656)))

def u3 {R : Type*} [CommRing R] (t : R) : R :=
  (25167564) + t*((-69427848) + t*((-211408815) + t*(49881057)))

theorem cubic (t : ℤ) :
    (u1 t)^3+(u2 t)^3+(u3 t)^3-((u1 t)+(u2 t)+(u3 t))*(den t)^2=
      210768*(den t)^3 := by
  unfold u1 u2 u3 den
  ring

def h1 (t : ℤ) : ℤ :=
  (-89758616431382396688408363365955580) + t*((-165120703189765473081488096487176769) + t*(-1469928877795926504187855020374054571))

def h2 (t : ℤ) : ℤ :=
  (-3064921470297873170579994797070666) + t*((-17347259537544462304780237417428100) + t*(-1095030460116567381950556679307967))

def contentBound : ℤ := 114772440742232236172295903482245035003792

theorem bezout (t : ℤ) : h1 t*den t+h2 t*(u2 t+u3 t)=contentBound := by
  unfold h1 h2 den u2 u3 contentBound
  ring

theorem common_prime (p t : ℤ) (hc : p ∣ den t) (hs : p ∣ u2 t+u3 t) :
    p ∣ contentBound := by
  rw [← bezout t]
  exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hs _)

theorem content_factors :
    contentBound=2^4*3^2*29^4*139*163^3*6977*268309961701373036633 := by
  norm_num [contentBound]

theorem modular_roots :
    (24^3-24-210768 : ℤ)%29=0 ∧ (96^3-96-210768 : ℤ)%139=0 ∧
    (56^3-56-210768 : ℤ)%163=0 ∧ (3591^3-3591-210768 : ℤ)%6977=0 ∧
    (81068105449397750045^3-81068105449397750045-210768 : ℤ)%268309961701373036633=0 := by
  decide +kernel

theorem dyadic_ready : ∀ t : ZMod 8, den (40*t)=4 ∧
    u1 (40*t)=4 ∧ u2 (40*t)=4 ∧ u3 (40*t)=4 := by decide +kernel

theorem five_ready : ∀ t : ZMod 5, den (40*t)≠0 := by decide +kernel

theorem nonconstant : u2 (0:ℤ)*u3 40 ≠ u2 40*u3 0 := by decide +kernel


theorem bezout2 (t : ℤ) :
    ((-210728638130904591076035401227906984) + t*((-802292649357736772102755124217586552) + t*(-1061729792628648681170618769856086106)))*den t +
    ((3655301656689166156526687793272178) + t*((14130896023349158487599758289035220) + t*(887277591135426443631950091506271)))*(u3 t+u1 t) = 80129955815129337754653659263317834203136 := by
  unfold den u3 u1
  ring

theorem content_factors2 :
    (80129955815129337754653659263317834203136 : ℤ)=2^19*3^10*7^3*29*139*6977*268309961701373036633 := by norm_num

theorem bezout3 (t : ℤ) :
    ((-7707382824740881044416680905024) + t*((-95649628929339692169748341803) + t*(-27128474542610398887512990479)))*den t +
    ((-9931817596076244778857034043234) + t*((2645661906944044688494945640492) + t*(219079562012655949668414534717)))*(u1 t+u2 t) = 1094350596551714635738259882155848846000 := by
  unfold den u1 u2
  ring

theorem content_factors3 :
    (1094350596551714635738259882155848846000 : ℤ)=2^4*3^3*5^3*29*139^4*6977*268309961701373036633 := by norm_num

theorem seven_ready : ∀ t : ZMod 7, den (280*t)≠0 := by decide +kernel

theorem norm_identity (t : ℤ) :
    (u1 t)^3-u1 t*(den t)^2-210768*(den t)^3 =
      (u2 t+u3 t)*((den t)^2-((u2 t)^2-u2 t*u3 t+(u3 t)^2)) := by
  linear_combination cubic t

end W9061577.TangentFamilies
