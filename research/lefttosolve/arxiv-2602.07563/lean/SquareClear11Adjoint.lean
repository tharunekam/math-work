import SquareClear11Data
import SquareAdjointTools
noncomputable section
namespace WastlundSquareClear11
open WastlundIntegerSchur WastlundSquareAdjointTools
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem adj_0_0 (u : ℂ) : ((1:ℂ)+(0:ℂ)*u) * w_0_0 u + (((-1):ℂ)+(0:ℂ)*u) * w_1_0 u + (((-1):ℂ)+(0:ℂ)*u) * w_1_1 u = 0 := by
  have hc : zeroList (plus (plus (affine 1 0 p_0_0) (affine (-1) 0 p_1_0)) (affine (-1) 0 p_1_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_0_0 w_1_0 w_1_1
  push_cast at h
  linear_combination h

theorem adj_1_0 (u : ℂ) : ((11:ℂ)+((-11):ℂ)*u) * w_1_0 u + ((0:ℂ)+((-11):ℂ)*u) * w_1_1 u + (((-2):ℂ)+(0:ℂ)*u) * w_2_0 u + (((-20):ℂ)+(0:ℂ)*u) * w_2_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 11 (-11) p_1_0) (affine 0 (-11) p_1_1)) (affine (-2) 0 p_2_0)) (affine (-20) 0 p_2_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_1_0 w_1_1 w_2_0 w_2_1
  push_cast at h
  linear_combination h

theorem adj_1_1 (u : ℂ) : ((1:ℂ)+(0:ℂ)*u) * w_1_1 u + (((-2):ℂ)+(0:ℂ)*u) * w_2_1 u + (((-2):ℂ)+(0:ℂ)*u) * w_2_2 u = 0 := by
  have hc : zeroList (plus (plus (affine 1 0 p_1_1) (affine (-2) 0 p_2_1)) (affine (-2) 0 p_2_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_1_1 w_2_1 w_2_2
  push_cast at h
  linear_combination h

theorem adj_2_0 (u : ℂ) : ((22:ℂ)+((-22):ℂ)*u) * w_2_0 u + ((0:ℂ)+((-220):ℂ)*u) * w_2_1 u + (((-3):ℂ)+(0:ℂ)*u) * w_3_0 u + (((-30):ℂ)+(0:ℂ)*u) * w_3_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 22 (-22) p_2_0) (affine 0 (-220) p_2_1)) (affine (-3) 0 p_3_0)) (affine (-30) 0 p_3_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_2_0 w_2_1 w_3_0 w_3_1
  push_cast at h
  linear_combination h

theorem adj_2_1 (u : ℂ) : ((20:ℂ)+((-11):ℂ)*u) * w_2_1 u + ((0:ℂ)+((-11):ℂ)*u) * w_2_2 u + (((-3):ℂ)+(0:ℂ)*u) * w_3_1 u + (((-27):ℂ)+(0:ℂ)*u) * w_3_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 20 (-11) p_2_1) (affine 0 (-11) p_2_2)) (affine (-3) 0 p_3_1)) (affine (-27) 0 p_3_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_2_1 w_2_2 w_3_1 w_3_2
  push_cast at h
  linear_combination h

theorem adj_2_2 (u : ℂ) : ((2:ℂ)+(0:ℂ)*u) * w_2_2 u + (((-3):ℂ)+(0:ℂ)*u) * w_3_2 u + (((-3):ℂ)+(0:ℂ)*u) * w_3_3 u = 0 := by
  have hc : zeroList (plus (plus (affine 2 0 p_2_2) (affine (-3) 0 p_3_2)) (affine (-3) 0 p_3_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_2_2 w_3_2 w_3_3
  push_cast at h
  linear_combination h

theorem adj_3_0 (u : ℂ) : ((33:ℂ)+((-33):ℂ)*u) * w_3_0 u + ((0:ℂ)+((-330):ℂ)*u) * w_3_1 u + (((-4):ℂ)+(0:ℂ)*u) * w_4_0 u + (((-40):ℂ)+(0:ℂ)*u) * w_4_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 33 (-33) p_3_0) (affine 0 (-330) p_3_1)) (affine (-4) 0 p_4_0)) (affine (-40) 0 p_4_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_3_0 w_3_1 w_4_0 w_4_1
  push_cast at h
  linear_combination h

theorem adj_3_1 (u : ℂ) : ((30:ℂ)+((-22):ℂ)*u) * w_3_1 u + ((0:ℂ)+((-198):ℂ)*u) * w_3_2 u + (((-4):ℂ)+(0:ℂ)*u) * w_4_1 u + (((-36):ℂ)+(0:ℂ)*u) * w_4_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 30 (-22) p_3_1) (affine 0 (-198) p_3_2)) (affine (-4) 0 p_4_1)) (affine (-36) 0 p_4_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_3_1 w_3_2 w_4_1 w_4_2
  push_cast at h
  linear_combination h

theorem adj_3_2 (u : ℂ) : ((27:ℂ)+((-11):ℂ)*u) * w_3_2 u + ((0:ℂ)+((-11):ℂ)*u) * w_3_3 u + (((-4):ℂ)+(0:ℂ)*u) * w_4_2 u + (((-32):ℂ)+(0:ℂ)*u) * w_4_3 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 27 (-11) p_3_2) (affine 0 (-11) p_3_3)) (affine (-4) 0 p_4_2)) (affine (-32) 0 p_4_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_3_2 w_3_3 w_4_2 w_4_3
  push_cast at h
  linear_combination h

theorem adj_3_3 (u : ℂ) : ((3:ℂ)+(0:ℂ)*u) * w_3_3 u + (((-4):ℂ)+(0:ℂ)*u) * w_4_3 u + (((-4):ℂ)+(0:ℂ)*u) * w_4_4 u = 0 := by
  have hc : zeroList (plus (plus (affine 3 0 p_3_3) (affine (-4) 0 p_4_3)) (affine (-4) 0 p_4_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_3_3 w_4_3 w_4_4
  push_cast at h
  linear_combination h

theorem adj_4_0 (u : ℂ) : ((44:ℂ)+((-44):ℂ)*u) * w_4_0 u + ((0:ℂ)+((-440):ℂ)*u) * w_4_1 u + (((-5):ℂ)+(0:ℂ)*u) * w_5_0 u + (((-50):ℂ)+(0:ℂ)*u) * w_5_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 44 (-44) p_4_0) (affine 0 (-440) p_4_1)) (affine (-5) 0 p_5_0)) (affine (-50) 0 p_5_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_4_0 w_4_1 w_5_0 w_5_1
  push_cast at h
  linear_combination h

theorem adj_4_1 (u : ℂ) : ((40:ℂ)+((-33):ℂ)*u) * w_4_1 u + ((0:ℂ)+((-297):ℂ)*u) * w_4_2 u + (((-5):ℂ)+(0:ℂ)*u) * w_5_1 u + (((-45):ℂ)+(0:ℂ)*u) * w_5_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 40 (-33) p_4_1) (affine 0 (-297) p_4_2)) (affine (-5) 0 p_5_1)) (affine (-45) 0 p_5_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_4_1 w_4_2 w_5_1 w_5_2
  push_cast at h
  linear_combination h

theorem adj_4_2 (u : ℂ) : ((36:ℂ)+((-22):ℂ)*u) * w_4_2 u + ((0:ℂ)+((-176):ℂ)*u) * w_4_3 u + (((-5):ℂ)+(0:ℂ)*u) * w_5_2 u + (((-40):ℂ)+(0:ℂ)*u) * w_5_3 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 36 (-22) p_4_2) (affine 0 (-176) p_4_3)) (affine (-5) 0 p_5_2)) (affine (-40) 0 p_5_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_4_2 w_4_3 w_5_2 w_5_3
  push_cast at h
  linear_combination h

theorem adj_4_3 (u : ℂ) : ((32:ℂ)+((-11):ℂ)*u) * w_4_3 u + ((0:ℂ)+((-11):ℂ)*u) * w_4_4 u + (((-5):ℂ)+(0:ℂ)*u) * w_5_3 u + (((-35):ℂ)+(0:ℂ)*u) * w_5_4 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 32 (-11) p_4_3) (affine 0 (-11) p_4_4)) (affine (-5) 0 p_5_3)) (affine (-35) 0 p_5_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_4_3 w_4_4 w_5_3 w_5_4
  push_cast at h
  linear_combination h

theorem adj_4_4 (u : ℂ) : ((4:ℂ)+(0:ℂ)*u) * w_4_4 u + (((-5):ℂ)+(0:ℂ)*u) * w_5_4 u + (((-5):ℂ)+(0:ℂ)*u) * w_5_5 u = 0 := by
  have hc : zeroList (plus (plus (affine 4 0 p_4_4) (affine (-5) 0 p_5_4)) (affine (-5) 0 p_5_5)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_4_4 w_5_4 w_5_5
  push_cast at h
  linear_combination h

theorem adj_5_0 (u : ℂ) : ((55:ℂ)+((-55):ℂ)*u) * w_5_0 u + ((0:ℂ)+((-550):ℂ)*u) * w_5_1 u + (((-6):ℂ)+(0:ℂ)*u) * w_6_0 u + (((-60):ℂ)+(0:ℂ)*u) * w_6_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 55 (-55) p_5_0) (affine 0 (-550) p_5_1)) (affine (-6) 0 p_6_0)) (affine (-60) 0 p_6_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_5_0 w_5_1 w_6_0 w_6_1
  push_cast at h
  linear_combination h

theorem adj_5_1 (u : ℂ) : ((50:ℂ)+((-44):ℂ)*u) * w_5_1 u + ((0:ℂ)+((-396):ℂ)*u) * w_5_2 u + (((-6):ℂ)+(0:ℂ)*u) * w_6_1 u + (((-54):ℂ)+(0:ℂ)*u) * w_6_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 50 (-44) p_5_1) (affine 0 (-396) p_5_2)) (affine (-6) 0 p_6_1)) (affine (-54) 0 p_6_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_5_1 w_5_2 w_6_1 w_6_2
  push_cast at h
  linear_combination h

theorem adj_5_2 (u : ℂ) : ((45:ℂ)+((-33):ℂ)*u) * w_5_2 u + ((0:ℂ)+((-264):ℂ)*u) * w_5_3 u + (((-6):ℂ)+(0:ℂ)*u) * w_6_2 u + (((-48):ℂ)+(0:ℂ)*u) * w_6_3 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 45 (-33) p_5_2) (affine 0 (-264) p_5_3)) (affine (-6) 0 p_6_2)) (affine (-48) 0 p_6_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_5_2 w_5_3 w_6_2 w_6_3
  push_cast at h
  linear_combination h

theorem adj_5_3 (u : ℂ) : ((40:ℂ)+((-22):ℂ)*u) * w_5_3 u + ((0:ℂ)+((-154):ℂ)*u) * w_5_4 u + (((-6):ℂ)+(0:ℂ)*u) * w_6_3 u + (((-42):ℂ)+(0:ℂ)*u) * w_6_4 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 40 (-22) p_5_3) (affine 0 (-154) p_5_4)) (affine (-6) 0 p_6_3)) (affine (-42) 0 p_6_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_5_3 w_5_4 w_6_3 w_6_4
  push_cast at h
  linear_combination h

theorem adj_5_4 (u : ℂ) : ((35:ℂ)+((-11):ℂ)*u) * w_5_4 u + ((0:ℂ)+((-11):ℂ)*u) * w_5_5 u + (((-6):ℂ)+(0:ℂ)*u) * w_6_4 u + (((-36):ℂ)+(0:ℂ)*u) * w_6_5 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 35 (-11) p_5_4) (affine 0 (-11) p_5_5)) (affine (-6) 0 p_6_4)) (affine (-36) 0 p_6_5)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_5_4 w_5_5 w_6_4 w_6_5
  push_cast at h
  linear_combination h

theorem adj_5_5 (u : ℂ) : ((5:ℂ)+(0:ℂ)*u) * w_5_5 u + (((-6):ℂ)+(0:ℂ)*u) * w_6_5 u + (((-6):ℂ)+(0:ℂ)*u) * w_6_6 u = 0 := by
  have hc : zeroList (plus (plus (affine 5 0 p_5_5) (affine (-6) 0 p_6_5)) (affine (-6) 0 p_6_6)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_5_5 w_6_5 w_6_6
  push_cast at h
  linear_combination h

theorem adj_6_0 (u : ℂ) : ((66:ℂ)+((-66):ℂ)*u) * w_6_0 u + ((0:ℂ)+((-660):ℂ)*u) * w_6_1 u + (((-7):ℂ)+(0:ℂ)*u) * w_7_0 u + (((-70):ℂ)+(0:ℂ)*u) * w_7_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 66 (-66) p_6_0) (affine 0 (-660) p_6_1)) (affine (-7) 0 p_7_0)) (affine (-70) 0 p_7_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_6_0 w_6_1 w_7_0 w_7_1
  push_cast at h
  linear_combination h

theorem adj_6_1 (u : ℂ) : ((60:ℂ)+((-55):ℂ)*u) * w_6_1 u + ((0:ℂ)+((-495):ℂ)*u) * w_6_2 u + (((-7):ℂ)+(0:ℂ)*u) * w_7_1 u + (((-63):ℂ)+(0:ℂ)*u) * w_7_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 60 (-55) p_6_1) (affine 0 (-495) p_6_2)) (affine (-7) 0 p_7_1)) (affine (-63) 0 p_7_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_6_1 w_6_2 w_7_1 w_7_2
  push_cast at h
  linear_combination h

theorem adj_6_2 (u : ℂ) : ((54:ℂ)+((-44):ℂ)*u) * w_6_2 u + ((0:ℂ)+((-352):ℂ)*u) * w_6_3 u + (((-7):ℂ)+(0:ℂ)*u) * w_7_2 u + (((-56):ℂ)+(0:ℂ)*u) * w_7_3 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 54 (-44) p_6_2) (affine 0 (-352) p_6_3)) (affine (-7) 0 p_7_2)) (affine (-56) 0 p_7_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_6_2 w_6_3 w_7_2 w_7_3
  push_cast at h
  linear_combination h

theorem adj_6_3 (u : ℂ) : ((48:ℂ)+((-33):ℂ)*u) * w_6_3 u + ((0:ℂ)+((-231):ℂ)*u) * w_6_4 u + (((-7):ℂ)+(0:ℂ)*u) * w_7_3 u + (((-49):ℂ)+(0:ℂ)*u) * w_7_4 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 48 (-33) p_6_3) (affine 0 (-231) p_6_4)) (affine (-7) 0 p_7_3)) (affine (-49) 0 p_7_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_6_3 w_6_4 w_7_3 w_7_4
  push_cast at h
  linear_combination h

theorem adj_6_4 (u : ℂ) : ((42:ℂ)+((-22):ℂ)*u) * w_6_4 u + ((0:ℂ)+((-132):ℂ)*u) * w_6_5 u + (((-7):ℂ)+(0:ℂ)*u) * w_7_4 u + (((-42):ℂ)+(0:ℂ)*u) * w_7_5 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 42 (-22) p_6_4) (affine 0 (-132) p_6_5)) (affine (-7) 0 p_7_4)) (affine (-42) 0 p_7_5)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_6_4 w_6_5 w_7_4 w_7_5
  push_cast at h
  linear_combination h

theorem adj_6_5 (u : ℂ) : ((36:ℂ)+((-11):ℂ)*u) * w_6_5 u + ((0:ℂ)+((-11):ℂ)*u) * w_6_6 u + (((-7):ℂ)+(0:ℂ)*u) * w_7_5 u + (((-35):ℂ)+(0:ℂ)*u) * w_7_6 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 36 (-11) p_6_5) (affine 0 (-11) p_6_6)) (affine (-7) 0 p_7_5)) (affine (-35) 0 p_7_6)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_6_5 w_6_6 w_7_5 w_7_6
  push_cast at h
  linear_combination h

theorem adj_6_6 (u : ℂ) : ((6:ℂ)+(0:ℂ)*u) * w_6_6 u + (((-7):ℂ)+(0:ℂ)*u) * w_7_6 u + (((-7):ℂ)+(0:ℂ)*u) * w_7_7 u = 0 := by
  have hc : zeroList (plus (plus (affine 6 0 p_6_6) (affine (-7) 0 p_7_6)) (affine (-7) 0 p_7_7)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_6_6 w_7_6 w_7_7
  push_cast at h
  linear_combination h

theorem adj_7_0 (u : ℂ) : ((77:ℂ)+((-77):ℂ)*u) * w_7_0 u + ((0:ℂ)+((-770):ℂ)*u) * w_7_1 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_0 u + (((-80):ℂ)+(0:ℂ)*u) * w_8_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 77 (-77) p_7_0) (affine 0 (-770) p_7_1)) (affine (-8) 0 p_8_0)) (affine (-80) 0 p_8_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_7_0 w_7_1 w_8_0 w_8_1
  push_cast at h
  linear_combination h

theorem adj_7_1 (u : ℂ) : ((70:ℂ)+((-66):ℂ)*u) * w_7_1 u + ((0:ℂ)+((-594):ℂ)*u) * w_7_2 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_1 u + (((-72):ℂ)+(0:ℂ)*u) * w_8_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 70 (-66) p_7_1) (affine 0 (-594) p_7_2)) (affine (-8) 0 p_8_1)) (affine (-72) 0 p_8_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_7_1 w_7_2 w_8_1 w_8_2
  push_cast at h
  linear_combination h

theorem adj_7_2 (u : ℂ) : ((63:ℂ)+((-55):ℂ)*u) * w_7_2 u + ((0:ℂ)+((-440):ℂ)*u) * w_7_3 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_2 u + (((-64):ℂ)+(0:ℂ)*u) * w_8_3 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 63 (-55) p_7_2) (affine 0 (-440) p_7_3)) (affine (-8) 0 p_8_2)) (affine (-64) 0 p_8_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_7_2 w_7_3 w_8_2 w_8_3
  push_cast at h
  linear_combination h

theorem adj_7_3 (u : ℂ) : ((56:ℂ)+((-44):ℂ)*u) * w_7_3 u + ((0:ℂ)+((-308):ℂ)*u) * w_7_4 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_3 u + (((-56):ℂ)+(0:ℂ)*u) * w_8_4 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 56 (-44) p_7_3) (affine 0 (-308) p_7_4)) (affine (-8) 0 p_8_3)) (affine (-56) 0 p_8_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_7_3 w_7_4 w_8_3 w_8_4
  push_cast at h
  linear_combination h

theorem adj_7_4 (u : ℂ) : ((49:ℂ)+((-33):ℂ)*u) * w_7_4 u + ((0:ℂ)+((-198):ℂ)*u) * w_7_5 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_4 u + (((-48):ℂ)+(0:ℂ)*u) * w_8_5 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 49 (-33) p_7_4) (affine 0 (-198) p_7_5)) (affine (-8) 0 p_8_4)) (affine (-48) 0 p_8_5)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_7_4 w_7_5 w_8_4 w_8_5
  push_cast at h
  linear_combination h

theorem adj_7_5 (u : ℂ) : ((42:ℂ)+((-22):ℂ)*u) * w_7_5 u + ((0:ℂ)+((-110):ℂ)*u) * w_7_6 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_5 u + (((-40):ℂ)+(0:ℂ)*u) * w_8_6 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 42 (-22) p_7_5) (affine 0 (-110) p_7_6)) (affine (-8) 0 p_8_5)) (affine (-40) 0 p_8_6)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_7_5 w_7_6 w_8_5 w_8_6
  push_cast at h
  linear_combination h

theorem adj_7_6 (u : ℂ) : ((35:ℂ)+((-11):ℂ)*u) * w_7_6 u + ((0:ℂ)+((-11):ℂ)*u) * w_7_7 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_6 u + (((-32):ℂ)+(0:ℂ)*u) * w_8_7 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 35 (-11) p_7_6) (affine 0 (-11) p_7_7)) (affine (-8) 0 p_8_6)) (affine (-32) 0 p_8_7)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_7_6 w_7_7 w_8_6 w_8_7
  push_cast at h
  linear_combination h

theorem adj_7_7 (u : ℂ) : ((7:ℂ)+(0:ℂ)*u) * w_7_7 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_7 u + (((-8):ℂ)+(0:ℂ)*u) * w_8_8 u = 0 := by
  have hc : zeroList (plus (plus (affine 7 0 p_7_7) (affine (-8) 0 p_8_7)) (affine (-8) 0 p_8_8)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_7_7 w_8_7 w_8_8
  push_cast at h
  linear_combination h

theorem adj_8_0 (u : ℂ) : ((88:ℂ)+((-88):ℂ)*u) * w_8_0 u + ((0:ℂ)+((-880):ℂ)*u) * w_8_1 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_0 u + (((-90):ℂ)+(0:ℂ)*u) * w_9_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 88 (-88) p_8_0) (affine 0 (-880) p_8_1)) (affine (-9) 0 p_9_0)) (affine (-90) 0 p_9_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_0 w_8_1 w_9_0 w_9_1
  push_cast at h
  linear_combination h

theorem adj_8_1 (u : ℂ) : ((80:ℂ)+((-77):ℂ)*u) * w_8_1 u + ((0:ℂ)+((-693):ℂ)*u) * w_8_2 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_1 u + (((-81):ℂ)+(0:ℂ)*u) * w_9_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 80 (-77) p_8_1) (affine 0 (-693) p_8_2)) (affine (-9) 0 p_9_1)) (affine (-81) 0 p_9_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_1 w_8_2 w_9_1 w_9_2
  push_cast at h
  linear_combination h

theorem adj_8_2 (u : ℂ) : ((72:ℂ)+((-66):ℂ)*u) * w_8_2 u + ((0:ℂ)+((-528):ℂ)*u) * w_8_3 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_2 u + (((-72):ℂ)+(0:ℂ)*u) * w_9_3 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 72 (-66) p_8_2) (affine 0 (-528) p_8_3)) (affine (-9) 0 p_9_2)) (affine (-72) 0 p_9_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_2 w_8_3 w_9_2 w_9_3
  push_cast at h
  linear_combination h

theorem adj_8_3 (u : ℂ) : ((64:ℂ)+((-55):ℂ)*u) * w_8_3 u + ((0:ℂ)+((-385):ℂ)*u) * w_8_4 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_3 u + (((-63):ℂ)+(0:ℂ)*u) * w_9_4 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 64 (-55) p_8_3) (affine 0 (-385) p_8_4)) (affine (-9) 0 p_9_3)) (affine (-63) 0 p_9_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_3 w_8_4 w_9_3 w_9_4
  push_cast at h
  linear_combination h

theorem adj_8_4 (u : ℂ) : ((56:ℂ)+((-44):ℂ)*u) * w_8_4 u + ((0:ℂ)+((-264):ℂ)*u) * w_8_5 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_4 u + (((-54):ℂ)+(0:ℂ)*u) * w_9_5 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 56 (-44) p_8_4) (affine 0 (-264) p_8_5)) (affine (-9) 0 p_9_4)) (affine (-54) 0 p_9_5)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_4 w_8_5 w_9_4 w_9_5
  push_cast at h
  linear_combination h

theorem adj_8_5 (u : ℂ) : ((48:ℂ)+((-33):ℂ)*u) * w_8_5 u + ((0:ℂ)+((-165):ℂ)*u) * w_8_6 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_5 u + (((-45):ℂ)+(0:ℂ)*u) * w_9_6 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 48 (-33) p_8_5) (affine 0 (-165) p_8_6)) (affine (-9) 0 p_9_5)) (affine (-45) 0 p_9_6)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_5 w_8_6 w_9_5 w_9_6
  push_cast at h
  linear_combination h

theorem adj_8_6 (u : ℂ) : ((40:ℂ)+((-22):ℂ)*u) * w_8_6 u + ((0:ℂ)+((-88):ℂ)*u) * w_8_7 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_6 u + (((-36):ℂ)+(0:ℂ)*u) * w_9_7 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 40 (-22) p_8_6) (affine 0 (-88) p_8_7)) (affine (-9) 0 p_9_6)) (affine (-36) 0 p_9_7)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_6 w_8_7 w_9_6 w_9_7
  push_cast at h
  linear_combination h

theorem adj_8_7 (u : ℂ) : ((32:ℂ)+((-11):ℂ)*u) * w_8_7 u + ((0:ℂ)+((-11):ℂ)*u) * w_8_8 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_7 u + (((-27):ℂ)+(0:ℂ)*u) * w_9_8 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 32 (-11) p_8_7) (affine 0 (-11) p_8_8)) (affine (-9) 0 p_9_7)) (affine (-27) 0 p_9_8)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_7 w_8_8 w_9_7 w_9_8
  push_cast at h
  linear_combination h

theorem adj_8_8 (u : ℂ) : ((8:ℂ)+(0:ℂ)*u) * w_8_8 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_8 u + (((-9):ℂ)+(0:ℂ)*u) * w_9_9 u = 0 := by
  have hc : zeroList (plus (plus (affine 8 0 p_8_8) (affine (-9) 0 p_9_8)) (affine (-9) 0 p_9_9)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_8_8 w_9_8 w_9_9
  push_cast at h
  linear_combination h

theorem adj_9_0 (u : ℂ) : ((99:ℂ)+((-99):ℂ)*u) * w_9_0 u + ((0:ℂ)+((-990):ℂ)*u) * w_9_1 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_0 u + (((-100):ℂ)+(0:ℂ)*u) * w_10_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 99 (-99) p_9_0) (affine 0 (-990) p_9_1)) (affine (-10) 0 p_10_0)) (affine (-100) 0 p_10_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_0 w_9_1 w_10_0 w_10_1
  push_cast at h
  linear_combination h

theorem adj_9_1 (u : ℂ) : ((90:ℂ)+((-88):ℂ)*u) * w_9_1 u + ((0:ℂ)+((-792):ℂ)*u) * w_9_2 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_1 u + (((-90):ℂ)+(0:ℂ)*u) * w_10_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 90 (-88) p_9_1) (affine 0 (-792) p_9_2)) (affine (-10) 0 p_10_1)) (affine (-90) 0 p_10_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_1 w_9_2 w_10_1 w_10_2
  push_cast at h
  linear_combination h

theorem adj_9_2 (u : ℂ) : ((81:ℂ)+((-77):ℂ)*u) * w_9_2 u + ((0:ℂ)+((-616):ℂ)*u) * w_9_3 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_2 u + (((-80):ℂ)+(0:ℂ)*u) * w_10_3 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 81 (-77) p_9_2) (affine 0 (-616) p_9_3)) (affine (-10) 0 p_10_2)) (affine (-80) 0 p_10_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_2 w_9_3 w_10_2 w_10_3
  push_cast at h
  linear_combination h

theorem adj_9_3 (u : ℂ) : ((72:ℂ)+((-66):ℂ)*u) * w_9_3 u + ((0:ℂ)+((-462):ℂ)*u) * w_9_4 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_3 u + (((-70):ℂ)+(0:ℂ)*u) * w_10_4 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 72 (-66) p_9_3) (affine 0 (-462) p_9_4)) (affine (-10) 0 p_10_3)) (affine (-70) 0 p_10_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_3 w_9_4 w_10_3 w_10_4
  push_cast at h
  linear_combination h

theorem adj_9_4 (u : ℂ) : ((63:ℂ)+((-55):ℂ)*u) * w_9_4 u + ((0:ℂ)+((-330):ℂ)*u) * w_9_5 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_4 u + (((-60):ℂ)+(0:ℂ)*u) * w_10_5 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 63 (-55) p_9_4) (affine 0 (-330) p_9_5)) (affine (-10) 0 p_10_4)) (affine (-60) 0 p_10_5)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_4 w_9_5 w_10_4 w_10_5
  push_cast at h
  linear_combination h

theorem adj_9_5 (u : ℂ) : ((54:ℂ)+((-44):ℂ)*u) * w_9_5 u + ((0:ℂ)+((-220):ℂ)*u) * w_9_6 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_5 u + (((-50):ℂ)+(0:ℂ)*u) * w_10_6 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 54 (-44) p_9_5) (affine 0 (-220) p_9_6)) (affine (-10) 0 p_10_5)) (affine (-50) 0 p_10_6)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_5 w_9_6 w_10_5 w_10_6
  push_cast at h
  linear_combination h

theorem adj_9_6 (u : ℂ) : ((45:ℂ)+((-33):ℂ)*u) * w_9_6 u + ((0:ℂ)+((-132):ℂ)*u) * w_9_7 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_6 u + (((-40):ℂ)+(0:ℂ)*u) * w_10_7 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 45 (-33) p_9_6) (affine 0 (-132) p_9_7)) (affine (-10) 0 p_10_6)) (affine (-40) 0 p_10_7)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_6 w_9_7 w_10_6 w_10_7
  push_cast at h
  linear_combination h

theorem adj_9_7 (u : ℂ) : ((36:ℂ)+((-22):ℂ)*u) * w_9_7 u + ((0:ℂ)+((-66):ℂ)*u) * w_9_8 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_7 u + (((-30):ℂ)+(0:ℂ)*u) * w_10_8 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 36 (-22) p_9_7) (affine 0 (-66) p_9_8)) (affine (-10) 0 p_10_7)) (affine (-30) 0 p_10_8)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_7 w_9_8 w_10_7 w_10_8
  push_cast at h
  linear_combination h

theorem adj_9_8 (u : ℂ) : ((27:ℂ)+((-11):ℂ)*u) * w_9_8 u + ((0:ℂ)+((-11):ℂ)*u) * w_9_9 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_8 u + (((-20):ℂ)+(0:ℂ)*u) * w_10_9 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 27 (-11) p_9_8) (affine 0 (-11) p_9_9)) (affine (-10) 0 p_10_8)) (affine (-20) 0 p_10_9)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_8 w_9_9 w_10_8 w_10_9
  push_cast at h
  linear_combination h

theorem adj_9_9 (u : ℂ) : ((9:ℂ)+(0:ℂ)*u) * w_9_9 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_9 u + (((-10):ℂ)+(0:ℂ)*u) * w_10_10 u = 0 := by
  have hc : zeroList (plus (plus (affine 9 0 p_9_9) (affine (-10) 0 p_10_9)) (affine (-10) 0 p_10_10)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_9_9 w_10_9 w_10_10
  push_cast at h
  linear_combination h

theorem adj_10_0 (u : ℂ) : ((110:ℂ)+((-110):ℂ)*u) * w_10_0 u + ((0:ℂ)+((-1100):ℂ)*u) * w_10_1 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_0 u + (((-110):ℂ)+(0:ℂ)*u) * w_11_1 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 110 (-110) p_10_0) (affine 0 (-1100) p_10_1)) (affine (-11) 0 p_11_0)) (affine (-110) 0 p_11_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_0 w_10_1 w_11_0 w_11_1
  push_cast at h
  linear_combination h

theorem adj_10_1 (u : ℂ) : ((100:ℂ)+((-99):ℂ)*u) * w_10_1 u + ((0:ℂ)+((-891):ℂ)*u) * w_10_2 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_1 u + (((-99):ℂ)+(0:ℂ)*u) * w_11_2 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 100 (-99) p_10_1) (affine 0 (-891) p_10_2)) (affine (-11) 0 p_11_1)) (affine (-99) 0 p_11_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_1 w_10_2 w_11_1 w_11_2
  push_cast at h
  linear_combination h

theorem adj_10_2 (u : ℂ) : ((90:ℂ)+((-88):ℂ)*u) * w_10_2 u + ((0:ℂ)+((-704):ℂ)*u) * w_10_3 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_2 u + (((-88):ℂ)+(0:ℂ)*u) * w_11_3 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 90 (-88) p_10_2) (affine 0 (-704) p_10_3)) (affine (-11) 0 p_11_2)) (affine (-88) 0 p_11_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_2 w_10_3 w_11_2 w_11_3
  push_cast at h
  linear_combination h

theorem adj_10_3 (u : ℂ) : ((80:ℂ)+((-77):ℂ)*u) * w_10_3 u + ((0:ℂ)+((-539):ℂ)*u) * w_10_4 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_3 u + (((-77):ℂ)+(0:ℂ)*u) * w_11_4 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 80 (-77) p_10_3) (affine 0 (-539) p_10_4)) (affine (-11) 0 p_11_3)) (affine (-77) 0 p_11_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_3 w_10_4 w_11_3 w_11_4
  push_cast at h
  linear_combination h

theorem adj_10_4 (u : ℂ) : ((70:ℂ)+((-66):ℂ)*u) * w_10_4 u + ((0:ℂ)+((-396):ℂ)*u) * w_10_5 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_4 u + (((-66):ℂ)+(0:ℂ)*u) * w_11_5 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 70 (-66) p_10_4) (affine 0 (-396) p_10_5)) (affine (-11) 0 p_11_4)) (affine (-66) 0 p_11_5)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_4 w_10_5 w_11_4 w_11_5
  push_cast at h
  linear_combination h

theorem adj_10_5 (u : ℂ) : ((60:ℂ)+((-55):ℂ)*u) * w_10_5 u + ((0:ℂ)+((-275):ℂ)*u) * w_10_6 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_5 u + (((-55):ℂ)+(0:ℂ)*u) * w_11_6 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 60 (-55) p_10_5) (affine 0 (-275) p_10_6)) (affine (-11) 0 p_11_5)) (affine (-55) 0 p_11_6)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_5 w_10_6 w_11_5 w_11_6
  push_cast at h
  linear_combination h

theorem adj_10_6 (u : ℂ) : ((50:ℂ)+((-44):ℂ)*u) * w_10_6 u + ((0:ℂ)+((-176):ℂ)*u) * w_10_7 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_6 u + (((-44):ℂ)+(0:ℂ)*u) * w_11_7 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 50 (-44) p_10_6) (affine 0 (-176) p_10_7)) (affine (-11) 0 p_11_6)) (affine (-44) 0 p_11_7)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_6 w_10_7 w_11_6 w_11_7
  push_cast at h
  linear_combination h

theorem adj_10_7 (u : ℂ) : ((40:ℂ)+((-33):ℂ)*u) * w_10_7 u + ((0:ℂ)+((-99):ℂ)*u) * w_10_8 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_7 u + (((-33):ℂ)+(0:ℂ)*u) * w_11_8 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 40 (-33) p_10_7) (affine 0 (-99) p_10_8)) (affine (-11) 0 p_11_7)) (affine (-33) 0 p_11_8)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_7 w_10_8 w_11_7 w_11_8
  push_cast at h
  linear_combination h

theorem adj_10_8 (u : ℂ) : ((30:ℂ)+((-22):ℂ)*u) * w_10_8 u + ((0:ℂ)+((-44):ℂ)*u) * w_10_9 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_8 u + (((-22):ℂ)+(0:ℂ)*u) * w_11_9 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 30 (-22) p_10_8) (affine 0 (-44) p_10_9)) (affine (-11) 0 p_11_8)) (affine (-22) 0 p_11_9)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_8 w_10_9 w_11_8 w_11_9
  push_cast at h
  linear_combination h

theorem adj_10_9 (u : ℂ) : ((20:ℂ)+((-11):ℂ)*u) * w_10_9 u + ((0:ℂ)+((-11):ℂ)*u) * w_10_10 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_9 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_10 u = 0 := by
  have hc : zeroList (plus (plus (plus (affine 20 (-11) p_10_9) (affine 0 (-11) p_10_10)) (affine (-11) 0 p_11_9)) (affine (-11) 0 p_11_10)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_9 w_10_10 w_11_9 w_11_10
  push_cast at h
  linear_combination h

theorem adj_10_10 (u : ℂ) : ((10:ℂ)+(0:ℂ)*u) * w_10_10 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_10 u + (((-11):ℂ)+(0:ℂ)*u) * w_11_11 u = 0 := by
  have hc : zeroList (plus (plus (affine 10 0 p_10_10) (affine (-11) 0 p_11_10)) (affine (-11) 0 p_11_11)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_10_10 w_11_10 w_11_11
  push_cast at h
  linear_combination h

theorem adj_11_0 (u : ℂ) : ((121:ℂ)+((-121):ℂ)*u) * w_11_0 u + ((0:ℂ)+((-1210):ℂ)*u) * w_11_1 u = 0 := by
  have hc : zeroList (plus (affine 121 (-121) p_11_0) (affine 0 (-1210) p_11_1)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_0 w_11_1
  push_cast at h
  linear_combination h

theorem adj_11_1 (u : ℂ) : ((110:ℂ)+((-110):ℂ)*u) * w_11_1 u + ((0:ℂ)+((-990):ℂ)*u) * w_11_2 u = 0 := by
  have hc : zeroList (plus (affine 110 (-110) p_11_1) (affine 0 (-990) p_11_2)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_1 w_11_2
  push_cast at h
  linear_combination h

theorem adj_11_2 (u : ℂ) : ((99:ℂ)+((-99):ℂ)*u) * w_11_2 u + ((0:ℂ)+((-792):ℂ)*u) * w_11_3 u = 0 := by
  have hc : zeroList (plus (affine 99 (-99) p_11_2) (affine 0 (-792) p_11_3)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_2 w_11_3
  push_cast at h
  linear_combination h

theorem adj_11_3 (u : ℂ) : ((88:ℂ)+((-88):ℂ)*u) * w_11_3 u + ((0:ℂ)+((-616):ℂ)*u) * w_11_4 u = 0 := by
  have hc : zeroList (plus (affine 88 (-88) p_11_3) (affine 0 (-616) p_11_4)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_3 w_11_4
  push_cast at h
  linear_combination h

theorem adj_11_4 (u : ℂ) : ((77:ℂ)+((-77):ℂ)*u) * w_11_4 u + ((0:ℂ)+((-462):ℂ)*u) * w_11_5 u = 0 := by
  have hc : zeroList (plus (affine 77 (-77) p_11_4) (affine 0 (-462) p_11_5)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_4 w_11_5
  push_cast at h
  linear_combination h

theorem adj_11_5 (u : ℂ) : ((66:ℂ)+((-66):ℂ)*u) * w_11_5 u + ((0:ℂ)+((-330):ℂ)*u) * w_11_6 u = 0 := by
  have hc : zeroList (plus (affine 66 (-66) p_11_5) (affine 0 (-330) p_11_6)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_5 w_11_6
  push_cast at h
  linear_combination h

theorem adj_11_6 (u : ℂ) : ((55:ℂ)+((-55):ℂ)*u) * w_11_6 u + ((0:ℂ)+((-220):ℂ)*u) * w_11_7 u = 0 := by
  have hc : zeroList (plus (affine 55 (-55) p_11_6) (affine 0 (-220) p_11_7)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_6 w_11_7
  push_cast at h
  linear_combination h

theorem adj_11_7 (u : ℂ) : ((44:ℂ)+((-44):ℂ)*u) * w_11_7 u + ((0:ℂ)+((-132):ℂ)*u) * w_11_8 u = 0 := by
  have hc : zeroList (plus (affine 44 (-44) p_11_7) (affine 0 (-132) p_11_8)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_7 w_11_8
  push_cast at h
  linear_combination h

theorem adj_11_8 (u : ℂ) : ((33:ℂ)+((-33):ℂ)*u) * w_11_8 u + ((0:ℂ)+((-66):ℂ)*u) * w_11_9 u = 0 := by
  have hc : zeroList (plus (affine 33 (-33) p_11_8) (affine 0 (-66) p_11_9)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_8 w_11_9
  push_cast at h
  linear_combination h

theorem adj_11_9 (u : ℂ) : ((22:ℂ)+((-22):ℂ)*u) * w_11_9 u + ((0:ℂ)+((-22):ℂ)*u) * w_11_10 u = 0 := by
  have hc : zeroList (plus (affine 22 (-22) p_11_9) (affine 0 (-22) p_11_10)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_9 w_11_10
  push_cast at h
  linear_combination h

theorem adj_11_10 (u : ℂ) : ((11:ℂ)+((-11):ℂ)*u) * w_11_10 u + ((0:ℂ)+((-11):ℂ)*u) * w_11_11 u = 0 := by
  have hc : zeroList (plus (affine 11 (-11) p_11_10) (affine 0 (-11) p_11_11)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_10 w_11_11
  push_cast at h
  linear_combination h

theorem adj_11_11 (u : ℂ) : ((11:ℂ)+(0:ℂ)*u) * w_11_11 u = D u := by
  have hc : zeroList (plus (affine 11 0 p_11_11) (mulC (-1) dp)) = true := by decide +kernel
  have h := zero_value u _ hc
  simp only [value_plus, value_affine, value_mulC] at h
  unfold w_11_11 D
  push_cast at h
  linear_combination h

theorem first (u : ℂ) : w_0_0 u = (4572288000:ℂ)*value u WastlundSquareSchurRank11.coefficients := by
  have h : p_0_0 = mulC 4572288000 WastlundSquareSchurRank11.coefficients := by decide +kernel
  rw [w_0_0, h, value_mulC] <;> norm_num

end WastlundSquareClear11
