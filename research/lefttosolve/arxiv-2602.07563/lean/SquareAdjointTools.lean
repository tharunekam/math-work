import IntegerSchurCertificate

namespace WastlundSquareAdjointTools
open WastlundIntegerSchur

def affine (a b : ℤ) (p : List ℤ) : List ℤ := plus (mulC a p) (0 :: mulC b p)
theorem value_affine (a b : ℤ) (u : ℂ) (p : List ℤ) :
    value u (affine a b p) = ((a:ℂ)+(b:ℂ)*u)*value u p := by
  simp [affine,value_plus,value_mulC,value]; ring

def zeroList : List ℤ → Bool
  | [] => true
  | a :: q => (a == 0) && zeroList q
theorem zero_value (u : ℂ) (p : List ℤ) (h : zeroList p = true) : value u p = 0 := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    change ((a == 0) && zeroList q) = true at h
    obtain ⟨ha,hq⟩ := Bool.and_eq_true_iff.mp h
    have h0 : a = 0 := by simpa using ha
    simp [value,h0,ih hq]

end WastlundSquareAdjointTools
