import RealRootCoverPolynomial
import Mathlib.Tactic.LinearCombination

namespace Erdos132.RealRootCover

def Holds (b : Bounds) (x : ℝ) : Prop := (b.1 : ℝ) ≤ x ∧ x ≤ (b.2 : ℝ)

private theorem add_holds {b c : Bounds} {x y : ℝ} (hx : Holds b x) (hy : Holds c y) :
    Holds (addBounds b c) (x+y) := by
  simp only [Holds,addBounds,Int.cast_add] at *
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

private theorem positive_mul_holds {b : Bounds} {lo hi : Int} {x z : ℝ}
    (hlo : 0 ≤ lo) (hx : Holds (lo,hi) x) (hz : Holds b z) :
    Holds (mulPositiveBounds lo hi b) (x*z) := by
  have nonnegative : (0:ℝ) ≤ x := (by exact_mod_cast hlo : (0:ℝ) ≤ lo).trans hx.1
  constructor
  · change ((if b.1<0 then hi*b.1 else lo*b.1 : Int) : ℝ) ≤ x*z
    split_ifs with neg
    · rw [Int.cast_mul]
      exact (mul_le_mul_of_nonpos_right hx.2 (by exact_mod_cast neg.le)).trans
        (mul_le_mul_of_nonneg_left hz.1 nonnegative)
    · rw [Int.cast_mul]
      exact (mul_le_mul_of_nonneg_right hx.1 (by exact_mod_cast le_of_not_gt neg)).trans
        (mul_le_mul_of_nonneg_left hz.1 nonnegative)
  · change x*z ≤ ((if b.2<0 then lo*b.2 else hi*b.2 : Int) : ℝ)
    split_ifs with neg
    · rw [Int.cast_mul]
      exact (mul_le_mul_of_nonneg_left hz.2 nonnegative).trans
        (mul_le_mul_of_nonpos_right hx.1 (by exact_mod_cast neg.le))
    · rw [Int.cast_mul]
      exact (mul_le_mul_of_nonneg_left hz.2 nonnegative).trans
        (mul_le_mul_of_nonneg_right hx.2 (by exact_mod_cast le_of_not_gt neg))

noncomputable def secant (x y : ℝ) : Coeffs → ℝ
  | [] => 0
  | _::p => val x p + y * secant x y p

theorem secant_identity (x y : ℝ) (p : Coeffs) :
    (x-y)*secant x y p = val x p - val y p := by
  induction p with
  | nil => simp [secant,val]
  | cons a p ih =>
    simp only [secant,val]
    linear_combination y * ih

theorem horner_encloses (p : Coeffs) {lo hi : Int} (hlo : 0 ≤ lo)
    {x y : ℝ} (hx : Holds (lo,hi) x) (hy : Holds (lo,hi) y) :
    Holds (hornerBounds lo hi p).1 (val x p) ∧
      Holds (hornerBounds lo hi p).2 (secant x y p) := by
  induction p with
  | nil => simp [hornerBounds,Holds,val,secant]
  | cons a p ih =>
    constructor
    · exact add_holds (b:=(a,a)) ⟨le_rfl,le_rfl⟩ (positive_mul_holds hlo hx ih.1)
    · exact add_holds ih.1 (positive_mul_holds hlo hy ih.2)

theorem unique_on_bay (p : Coeffs) (den lo hi : Int) (hden : 0 < den) (hlo : 0 ≤ lo)
    (guard : uniqueGuard p den lo hi = true) (x y : ℝ)
    (hx : Holds (lo,hi) ((den : ℝ)*x)) (hy : Holds (lo,hi) ((den : ℝ)*y))
    (zx : val x p=0) (zy : val y p=0) : x=y := by
  let q := hom p [0,1] [den]
  have root (z : ℝ) (hz : val z p=0) : val ((den : ℝ)*z) q=0 := by
    apply Eq.trans (val_hom _ z p _ _ ?_) (by rw [hz,mul_zero])
    simp [val,mul_comm]
  have bounds := (horner_encloses q hlo hx hy).2
  have sg : 0 < (hornerBounds lo hi q).2.1 ∨ (hornerBounds lo hi q).2.2 < 0 :=
    of_decide_eq_true guard
  have nz : secant ((den : ℝ)*x) ((den : ℝ)*y) q ≠ 0 := by
    rcases sg with pos | neg
    · have h : (0:ℝ) < (hornerBounds lo hi q).2.1 := by exact_mod_cast pos
      exact ne_of_gt (h.trans_le bounds.1)
    · have h : ((hornerBounds lo hi q).2.2 : ℝ) < 0 := by exact_mod_cast neg
      exact ne_of_lt (bounds.2.trans_lt h)
  have identity := secant_identity ((den : ℝ)*x) ((den : ℝ)*y) q
  rw [root x zx,root y zy,sub_self] at identity
  have hz := (mul_eq_zero.mp identity).resolve_right nz
  have hz' : (den : ℝ)*(x-y)=0 := by linear_combination hz
  have denzero : (den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hden
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left denzero)

end Erdos132.RealRootCover
#print axioms Erdos132.RealRootCover.unique_on_bay
