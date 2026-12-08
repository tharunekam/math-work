import RoundedIntervalCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

namespace Erdos132.RoundedInterval

def Rep (D : Int) (a : Box) (x : ℝ) : Prop :=
  (lower a : ℝ) ≤ D*x ∧ D*x ≤ (upper a : ℝ)

theorem whole_rep {D l u : Int} {x : ℝ} (hx : (l : ℝ) ≤ D*x ∧ D*x ≤ (u : ℝ)) :
    Rep D (whole l u) x := hx

theorem zero_rep (D : Int) : Rep D zero 0 := by simp [Rep,zero,whole,lower,upper]

theorem one_rep (D : Int) : Rep D (one D) 1 := by simp [Rep,one,whole,lower,upper]

theorem add_rep {D : Int} {a b : Box} {x y : ℝ} (ha : Rep D a x) (hb : Rep D b y) :
    Rep D (add a b) (x+y) := by
  change (↑(lower a + lower b) : ℝ) ≤ D*(x+y) ∧ D*(x+y) ≤ (↑(upper a + upper b) : ℝ)
  push_cast
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem sub_rep {D : Int} {a b : Box} {x y : ℝ} (ha : Rep D a x) (hb : Rep D b y) :
    Rep D (sub a b) (x-y) := by
  change (↑(lower a - upper b) : ℝ) ≤ D*(x-y) ∧ D*(x-y) ≤ (↑(upper a - lower b) : ℝ)
  push_cast
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem half_rep {D : Int} {a : Box} {x : ℝ} (ha : Rep D a x) (ok : (half a).ok=true) :
    Rep D (half a) (x/2) := by
  have h : 2*lower (half a) ≤ lower a ∧ upper a ≤ 2*upper (half a) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have p : (2:ℝ)*lower (half a) ≤ lower a := by exact_mod_cast h.1
  have q : (upper a:ℝ) ≤ 2*upper (half a) := by exact_mod_cast h.2
  constructor <;> linarith only [p,q,ha.1,ha.2]

private theorem affine_lower {z l u m b : ℝ} (hl : l≤z) (hu : z≤u)
    (h1 : b≤m*l) (h2 : b≤m*u) : b≤m*z := by
  rcases le_total 0 m with hm|hm
  · exact h1.trans (mul_le_mul_of_nonneg_left hl hm)
  · exact h2.trans (mul_le_mul_of_nonpos_left hu hm)

private theorem affine_upper {z l u m b : ℝ} (hl : l≤z) (hu : z≤u)
    (h1 : m*l≤b) (h2 : m*u≤b) : m*z≤b := by
  rcases le_total 0 m with hm|hm
  · exact (mul_le_mul_of_nonneg_left hu hm).trans h2
  · exact (mul_le_mul_of_nonpos_left hl hm).trans h1

theorem mul_rep {D : Int} {a b : Box} {x y : ℝ} (hD : 0<D)
    (ha : Rep D a x) (hb : Rep D b y) (ok : (mul D a b).ok=true) :
    Rep D (mul D a b) (x*y) := by
  let o:=mul D a b
  have h : D*lower o ≤ lower a*lower b ∧ D*lower o ≤ lower a*upper b ∧
      D*lower o ≤ upper a*lower b ∧ D*lower o ≤ upper a*upper b ∧
      lower a*lower b ≤ D*upper o ∧ lower a*upper b ≤ D*upper o ∧
      upper a*lower b ≤ D*upper o ∧ upper a*upper b ≤ D*upper o :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have hh : (D:ℝ)*lower o ≤ (lower a:ℝ)*lower b ∧ (D:ℝ)*lower o ≤ (lower a:ℝ)*upper b ∧
      (D:ℝ)*lower o ≤ (upper a:ℝ)*lower b ∧ (D:ℝ)*lower o ≤ (upper a:ℝ)*upper b ∧
      (lower a:ℝ)*lower b ≤ (D:ℝ)*upper o ∧ (lower a:ℝ)*upper b ≤ (D:ℝ)*upper o ∧
      (upper a:ℝ)*lower b ≤ (D:ℝ)*upper o ∧ (upper a:ℝ)*upper b ≤ (D:ℝ)*upper o := by exact_mod_cast h
  obtain ⟨ll,lu,ul,uu,LL,LU,UL,UU⟩ := hh
  have pos : (0:ℝ)<D := by exact_mod_cast hD
  have h1:=affine_lower hb.1 hb.2 ll lu
  have h2:=affine_lower hb.1 hb.2 ul uu
  have h3:=affine_upper hb.1 hb.2 LL LU
  have h4:=affine_upper hb.1 hb.2 UL UU
  have lo := affine_lower ha.1 ha.2 (by simpa only [mul_comm] using h1 : (D:ℝ)*lower o ≤ (D*y)*lower a)
      (by simpa only [mul_comm] using h2)
  have hi := affine_upper ha.1 ha.2 (by simpa only [mul_comm] using h3 : (D*y)*lower a ≤ (D:ℝ)*upper o)
      (by simpa only [mul_comm] using h4)
  constructor
  · apply (mul_le_mul_left pos).mp
    calc
      (D:ℝ)*lower o ≤ (D*y)*(D*x) := lo
      _ = D*(D*(x*y)) := by ring
  · apply (mul_le_mul_left pos).mp
    calc
      (D:ℝ)*(D*(x*y)) = (D*y)*(D*x) := by ring
      _ ≤ D*upper o := hi

theorem divPos_rep {D : Int} {a b : Box} {x y : ℝ} (hD : 0<D) (ha : Rep D a x)
    (hb : Rep D b y) (ok : (divPos D a b).ok=true) : Rep D (divPos D a b) (x/y) := by
  let o:=divPos D a b
  have h : 0<lower b ∧ lower o*lower b≤D*lower a ∧ lower o*upper b≤D*lower a ∧
      D*upper a≤upper o*lower b ∧ D*upper a≤upper o*upper b :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have hh : (0:ℝ)<lower b ∧ (lower o:ℝ)*lower b≤(D:ℝ)*lower a ∧
      (lower o:ℝ)*upper b≤(D:ℝ)*lower a ∧ (D:ℝ)*upper a≤(upper o:ℝ)*lower b ∧
      (D:ℝ)*upper a≤(upper o:ℝ)*upper b := by exact_mod_cast h
  obtain ⟨bl,ll,lu,hl,hu⟩:=hh
  have pos : (0:ℝ)<D := by exact_mod_cast hD
  have hy : 0<y := (mul_pos_iff_of_pos_left pos).mp (bl.trans_le hb.1)
  have lo := (affine_upper hb.1 hb.2 ll lu).trans (mul_le_mul_of_nonneg_left ha.1 pos.le)
  have hi := (mul_le_mul_of_nonneg_left ha.2 pos.le).trans (affine_lower hb.1 hb.2 hl hu)
  constructor
  · rw [←mul_div_assoc]
    apply (le_div_iff₀ hy).mpr
    apply (mul_le_mul_left pos).mp
    calc
      (D:ℝ)*(lower o*y) = lower o*(D*y) := by ring
      _ ≤ D*(D*x) := lo
  · rw [←mul_div_assoc]
    apply (div_le_iff₀ hy).mpr
    apply (mul_le_mul_left pos).mp
    calc
      (D:ℝ)*(D*x) ≤ upper o*(D*y) := hi
      _ = D*(upper o*y) := by ring

end Erdos132.RoundedInterval
#print axioms Erdos132.RoundedInterval.mul_rep
#print axioms Erdos132.RoundedInterval.divPos_rep
