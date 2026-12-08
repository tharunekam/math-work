import DecagonObserverLaw
import Mathlib.Tactic

namespace Erdos132.DecagonObserverLaw

def radLo : Fin 7 → Int := ![182772,264726,415423,617634,636795,813073,925387]
def radHi : Fin 7 → Int := ![183572,265526,416223,618434,637595,813873,926187]
def cosLo : Fin 5 → Int := ![951056,587785,0,587785,951056]
def cosHi : Fin 5 → Int := ![951057,587786,0,587786,951057]
def oldLo : Fin 4 → Int := ![381964,1381964,2618032,3618032]
def oldHi : Fin 4 → Int := ![381968,1381968,2618036,3618036]
def hitJ : Fin 7 → Fin 5 := ![4,3,0,2,4,3,4]
def hitH : Fin 7 → Fin 4 := ![1,1,0,1,2,2,3]
def million : Int := 1000000

def voiceLo (k : Fin 7) (i : Fin 5) : Int :=
  million^2 + radLo k * radLo k +
    if i.val < 3 then -(2*radHi k*cosHi i) else 2*radLo k*cosLo i
def voiceHi (k : Fin 7) (i : Fin 5) : Int :=
  million^2 + radHi k * radHi k +
    if i.val < 3 then -(2*radLo k*cosLo i) else 2*radHi k*cosHi i

def maybeOverlap (a b c d : Int) : Prop := a ≤ d ∧ c ≤ b
instance (a b c d : Int) : Decidable (maybeOverlap a b c d) :=
  inferInstanceAs (Decidable (a ≤ d ∧ c ≤ b))

def maybeOld (k : Fin 7) : Finset (Fin 5 × Fin 4) :=
  Finset.univ.filter (fun p => maybeOverlap (voiceLo k p.1) (voiceHi k p.1)
    (oldLo p.2*million) (oldHi p.2*million))
def maybeFresh (k l : Fin 7) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p => p.1 ≠ hitJ k ∧ p.2 ≠ hitJ l ∧
    maybeOverlap (voiceLo k p.1) (voiceHi k p.1) (voiceLo l p.2) (voiceHi l p.2))

theorem single_old : ∀ k : Fin 7, (maybeOld k).card ≤ 1 := by decide +kernel
set_option maxHeartbeats 0 in
theorem single_fresh : ∀ k l : Fin 7, k ≠ l → (maybeFresh k l).card ≤ 1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem radius_enclosed {a b g : ℝ} (F : Frame a b g) (k : Fin 7) :
    (radLo k : ℝ) ≤ 1000000*oldHitRadius a b g k ∧
    1000000*oldHitRadius a b g k ≤ (radHi k : ℝ) := by
  have B := frame_bounds F
  fin_cases k
  · let W : ℝ := (-a)^2+((5-g)/2)-1
    have formula : W = ((5+g)/8)+((5-g)/2)-1 := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq]
    have W0 : 0 ≤ W := by linarith only [formula,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    have rtlo : (11340/10000 : ℝ) ≤ Real.sqrt W := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < 11340/10000+Real.sqrt W by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    have rthi : Real.sqrt W ≤ (11345/10000 : ℝ) := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < Real.sqrt W+11345/10000 by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    change (182772:ℝ) ≤ 1000000*((-a) + Real.sqrt W) ∧ 1000000*((-a) + Real.sqrt W) ≤ (183572:ℝ)
    constructor <;> linarith only [rtlo,rthi,B.al,B.au,B.bl,B.bu]
  · let W : ℝ := (-b)^2+((5-g)/2)-1
    have formula : W = ((5-g)/8)+((5-g)/2)-1 := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq]
    have W0 : 0 ≤ W := by linarith only [formula,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    have rtlo : (8527/10000 : ℝ) ≤ Real.sqrt W := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < 8527/10000+Real.sqrt W by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    have rthi : Real.sqrt W ≤ (8532/10000 : ℝ) := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < Real.sqrt W+8532/10000 by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    change (264726:ℝ) ≤ 1000000*((-b) + Real.sqrt W) ∧ 1000000*((-b) + Real.sqrt W) ≤ (265526:ℝ)
    constructor <;> linarith only [rtlo,rthi,B.al,B.au,B.bl,B.bu]
  · let W : ℝ := a^2+((3-g)/2)-1
    have formula : W = ((5+g)/8)+((3-g)/2)-1 := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq]
    have W0 : 0 ≤ W := by linarith only [formula,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    have rtlo : (5350/10000 : ℝ) ≤ Real.sqrt W := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < 5350/10000+Real.sqrt W by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    have rthi : Real.sqrt W ≤ (5355/10000 : ℝ) := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < Real.sqrt W+5355/10000 by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    change (415423:ℝ) ≤ 1000000*(a - Real.sqrt W) ∧ 1000000*(a - Real.sqrt W) ≤ (416223:ℝ)
    constructor <;> linarith only [rtlo,rthi,B.al,B.au,B.bl,B.bu]
  · let W : ℝ := (0:ℝ)^2+((5-g)/2)-1
    have formula : W = (0:ℝ)+((5-g)/2)-1 := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq]
    have W0 : 0 ≤ W := by linarith only [formula,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    have rtlo : (6178/10000 : ℝ) ≤ Real.sqrt W := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < 6178/10000+Real.sqrt W by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    have rthi : Real.sqrt W ≤ (6183/10000 : ℝ) := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < Real.sqrt W+6183/10000 by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    change (617634:ℝ) ≤ 1000000*((0:ℝ) + Real.sqrt W) ∧ 1000000*((0:ℝ) + Real.sqrt W) ≤ (618434:ℝ)
    constructor <;> linarith only [rtlo,rthi,B.al,B.au,B.bl,B.bu]
  · let W : ℝ := (-a)^2+((3+g)/2)-1
    have formula : W = ((5+g)/8)+((3+g)/2)-1 := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq]
    have W0 : 0 ≤ W := by linarith only [formula,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    have rtlo : (15880/10000 : ℝ) ≤ Real.sqrt W := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < 15880/10000+Real.sqrt W by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    have rthi : Real.sqrt W ≤ (15885/10000 : ℝ) := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < Real.sqrt W+15885/10000 by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    change (636795:ℝ) ≤ 1000000*((-a) + Real.sqrt W) ∧ 1000000*((-a) + Real.sqrt W) ≤ (637595:ℝ)
    constructor <;> linarith only [rtlo,rthi,B.al,B.au,B.bl,B.bu]
  · let W : ℝ := (-b)^2+((3+g)/2)-1
    have formula : W = ((5-g)/8)+((3+g)/2)-1 := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq]
    have W0 : 0 ≤ W := by linarith only [formula,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    have rtlo : (14010/10000 : ℝ) ≤ Real.sqrt W := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < 14010/10000+Real.sqrt W by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    have rthi : Real.sqrt W ≤ (14015/10000 : ℝ) := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < Real.sqrt W+14015/10000 by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    change (813073:ℝ) ≤ 1000000*((-b) + Real.sqrt W) ∧ 1000000*((-b) + Real.sqrt W) ≤ (813873:ℝ)
    constructor <;> linarith only [rtlo,rthi,B.al,B.au,B.bl,B.bu]
  · let W : ℝ := (-a)^2+((5+g)/2)-1
    have formula : W = ((5+g)/8)+((5+g)/2)-1 := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq]
    have W0 : 0 ≤ W := by linarith only [formula,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    have rtlo : (18766/10000 : ℝ) ≤ Real.sqrt W := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < 18766/10000+Real.sqrt W by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    have rthi : Real.sqrt W ≤ (18771/10000 : ℝ) := by
      by_contra! bad
      have p := mul_pos (sub_pos.mpr bad)
        (show 0 < Real.sqrt W+18771/10000 by nlinarith only [Real.sqrt_nonneg W])
      nlinarith only [p,sqr,formula,B.gl,B.gu]
    change (925387:ℝ) ≤ 1000000*((-a) + Real.sqrt W) ∧ 1000000*((-a) + Real.sqrt W) ≤ (926187:ℝ)
    constructor <;> linarith only [rtlo,rthi,B.al,B.au,B.bl,B.bu]

set_option maxHeartbeats 0 in
theorem actual_old {a b g : ℝ} (F : Frame a b g) (k : Fin 7) :
    spoke (cosine a b (hitJ k)) (oldHitRadius a b g k) = old g (hitH k) := by
  have B := frame_bounds F
  fin_cases k
  · let W : ℝ := (-a)^2+((5-g)/2)-1
    have W0 : 0 ≤ W := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    change 1+((-a)+Real.sqrt W)*((-a)+Real.sqrt W)-2*((-a)+Real.sqrt W)*(-a)=((5-g)/2)
    dsimp [W] at sqr ⊢
    nlinarith only [sqr]
  · let W : ℝ := (-b)^2+((5-g)/2)-1
    have W0 : 0 ≤ W := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    change 1+((-b)+Real.sqrt W)*((-b)+Real.sqrt W)-2*((-b)+Real.sqrt W)*(-b)=((5-g)/2)
    dsimp [W] at sqr ⊢
    nlinarith only [sqr]
  · let W : ℝ := a^2+((3-g)/2)-1
    have W0 : 0 ≤ W := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    change 1+(a-Real.sqrt W)*(a-Real.sqrt W)-2*(a-Real.sqrt W)*a=((3-g)/2)
    dsimp [W] at sqr ⊢
    nlinarith only [sqr]
  · let W : ℝ := (0:ℝ)^2+((5-g)/2)-1
    have W0 : 0 ≤ W := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    change 1+((0:ℝ)+Real.sqrt W)*((0:ℝ)+Real.sqrt W)-2*((0:ℝ)+Real.sqrt W)*(0:ℝ)=((5-g)/2)
    dsimp [W] at sqr ⊢
    nlinarith only [sqr]
  · let W : ℝ := (-a)^2+((3+g)/2)-1
    have W0 : 0 ≤ W := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    change 1+((-a)+Real.sqrt W)*((-a)+Real.sqrt W)-2*((-a)+Real.sqrt W)*(-a)=((3+g)/2)
    dsimp [W] at sqr ⊢
    nlinarith only [sqr]
  · let W : ℝ := (-b)^2+((3+g)/2)-1
    have W0 : 0 ≤ W := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    change 1+((-b)+Real.sqrt W)*((-b)+Real.sqrt W)-2*((-b)+Real.sqrt W)*(-b)=((3+g)/2)
    dsimp [W] at sqr ⊢
    nlinarith only [sqr]
  · let W : ℝ := (-a)^2+((5+g)/2)-1
    have W0 : 0 ≤ W := by
      dsimp [W]; nlinarith only [F.a_sq,F.b_sq,B.gl,B.gu]
    have sqr := Real.sq_sqrt W0
    change 1+((-a)+Real.sqrt W)*((-a)+Real.sqrt W)-2*((-a)+Real.sqrt W)*(-a)=((5+g)/2)
    dsimp [W] at sqr ⊢
    nlinarith only [sqr]

theorem old_enclosed {a b g : ℝ} (F : Frame a b g) (h : Fin 4) :
    ((oldLo h*million : Int):ℝ) ≤ 1000000000000*old g h ∧
    1000000000000*old g h ≤ ((oldHi h*million : Int):ℝ) := by
  have B := frame_bounds F
  fin_cases h
  · change (381964000000:ℝ) ≤ 1000000000000*((3-g)/2) ∧ 1000000000000*((3-g)/2) ≤ (381968000000:ℝ)
    constructor <;> linarith only [B.gl,B.gu]
  · change (1381964000000:ℝ) ≤ 1000000000000*((5-g)/2) ∧ 1000000000000*((5-g)/2) ≤ (1381968000000:ℝ)
    constructor <;> linarith only [B.gl,B.gu]
  · change (2618032000000:ℝ) ≤ 1000000000000*((3+g)/2) ∧ 1000000000000*((3+g)/2) ≤ (2618036000000:ℝ)
    constructor <;> linarith only [B.gl,B.gu]
  · change (3618032000000:ℝ) ≤ 1000000000000*((5+g)/2) ∧ 1000000000000*((5+g)/2) ≤ (3618036000000:ℝ)
    constructor <;> linarith only [B.gl,B.gu]

private theorem positive_bounds {L U C D x y : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hx : L ≤ x ∧ x ≤ U) (hy : C ≤ y ∧ y ≤ D) :
    L*L ≤ x*x ∧ x*x ≤ U*U ∧ L*C ≤ x*y ∧ x*y ≤ U*D := by
  have xx := hL.trans hx.1
  have yy := hC.trans hy.1
  have uu := xx.trans hx.2
  exact ⟨mul_le_mul hx.1 hx.1 hL xx, mul_le_mul hx.2 hx.2 xx uu,
    mul_le_mul hx.1 hy.1 hC xx, mul_le_mul hx.2 hy.2 yy uu⟩

set_option maxHeartbeats 0 in
theorem voice_enclosed {a b g : ℝ} (F : Frame a b g) (k : Fin 7) (i : Fin 5) :
    ((voiceLo k i:Int):ℝ) ≤ 1000000000000*spoke (cosine a b i) (oldHitRadius a b g k) ∧
    1000000000000*spoke (cosine a b i) (oldHitRadius a b g k) ≤ ((voiceHi k i:Int):ℝ) := by
  set r := oldHitRadius a b g k
  have B := frame_bounds F
  have R : (radLo k:ℝ) ≤ 1000000*r ∧ 1000000*r ≤ (radHi k:ℝ) := radius_enclosed F k
  have nL : 0 ≤ (radLo k:ℝ) := by fin_cases k <;> norm_num [radLo]
  fin_cases i
  · have Y : (951056:ℝ) ≤ 1000000*a ∧ 1000000*a ≤ (951057:ℝ) := by
      constructor <;> linarith only [B.al,B.au,B.bl,B.bu]
    have P := positive_bounds nL (show (0:ℝ) ≤ 951056 by norm_num) R Y
    have L : 1000000000000+(radLo k:ℝ)*(radLo k:ℝ)-2*(radHi k:ℝ)*951057 ≤ 1000000000000*(1+r*r-2*r*a) := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    have U : 1000000000000*(1+r*r-2*r*a) ≤ 1000000000000+(radHi k:ℝ)*(radHi k:ℝ)-2*(radLo k:ℝ)*951056 := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    simpa [voiceLo,voiceHi,cosLo,cosHi,million,cosine,spoke,Int.cast_add,Int.cast_mul,Int.cast_neg] using And.intro L U
  · have Y : (587785:ℝ) ≤ 1000000*b ∧ 1000000*b ≤ (587786:ℝ) := by
      constructor <;> linarith only [B.al,B.au,B.bl,B.bu]
    have P := positive_bounds nL (show (0:ℝ) ≤ 587785 by norm_num) R Y
    have L : 1000000000000+(radLo k:ℝ)*(radLo k:ℝ)-2*(radHi k:ℝ)*587786 ≤ 1000000000000*(1+r*r-2*r*b) := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    have U : 1000000000000*(1+r*r-2*r*b) ≤ 1000000000000+(radHi k:ℝ)*(radHi k:ℝ)-2*(radLo k:ℝ)*587785 := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    simpa [voiceLo,voiceHi,cosLo,cosHi,million,cosine,spoke,Int.cast_add,Int.cast_mul,Int.cast_neg] using And.intro L U
  · have Y : (0:ℝ) ≤ 1000000*(0:ℝ) ∧ 1000000*(0:ℝ) ≤ (0:ℝ) := by
      constructor <;> linarith only [B.al,B.au,B.bl,B.bu]
    have P := positive_bounds nL (show (0:ℝ) ≤ 0 by norm_num) R Y
    have L : 1000000000000+(radLo k:ℝ)*(radLo k:ℝ)-2*(radHi k:ℝ)*0 ≤ 1000000000000*(1+r*r-2*r*(0:ℝ)) := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    have U : 1000000000000*(1+r*r-2*r*(0:ℝ)) ≤ 1000000000000+(radHi k:ℝ)*(radHi k:ℝ)-2*(radLo k:ℝ)*0 := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    simpa [voiceLo,voiceHi,cosLo,cosHi,million,cosine,spoke,Int.cast_add,Int.cast_mul,Int.cast_neg] using And.intro L U
  · have Y : (587785:ℝ) ≤ 1000000*b ∧ 1000000*b ≤ (587786:ℝ) := by
      constructor <;> linarith only [B.al,B.au,B.bl,B.bu]
    have P := positive_bounds nL (show (0:ℝ) ≤ 587785 by norm_num) R Y
    have L : 1000000000000+(radLo k:ℝ)*(radLo k:ℝ)+2*(radLo k:ℝ)*587785 ≤ 1000000000000*(1+r*r-2*r*(-b)) := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    have U : 1000000000000*(1+r*r-2*r*(-b)) ≤ 1000000000000+(radHi k:ℝ)*(radHi k:ℝ)+2*(radHi k:ℝ)*587786 := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    simpa [voiceLo,voiceHi,cosLo,cosHi,million,cosine,spoke,Int.cast_add,Int.cast_mul,Int.cast_neg] using And.intro L U
  · have Y : (951056:ℝ) ≤ 1000000*a ∧ 1000000*a ≤ (951057:ℝ) := by
      constructor <;> linarith only [B.al,B.au,B.bl,B.bu]
    have P := positive_bounds nL (show (0:ℝ) ≤ 951056 by norm_num) R Y
    have L : 1000000000000+(radLo k:ℝ)*(radLo k:ℝ)+2*(radLo k:ℝ)*951056 ≤ 1000000000000*(1+r*r-2*r*(-a)) := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    have U : 1000000000000*(1+r*r-2*r*(-a)) ≤ 1000000000000+(radHi k:ℝ)*(radHi k:ℝ)+2*(radHi k:ℝ)*951057 := by nlinarith only [P.1,P.2.1,P.2.2.1,P.2.2.2]
    simpa [voiceLo,voiceHi,cosLo,cosHi,million,cosine,spoke,Int.cast_add,Int.cast_mul,Int.cast_neg] using And.intro L U

end Erdos132.DecagonObserverLaw

#print axioms Erdos132.DecagonObserverLaw.radius_enclosed
#print axioms Erdos132.DecagonObserverLaw.actual_old
#print axioms Erdos132.DecagonObserverLaw.voice_enclosed
#print axioms Erdos132.DecagonObserverLaw.single_fresh
