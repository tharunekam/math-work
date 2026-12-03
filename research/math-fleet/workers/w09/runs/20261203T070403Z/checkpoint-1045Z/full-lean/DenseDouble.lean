import DenseScalar
import RoundedMixture
import Mathlib.Tactic.IntervalCases

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

def doubleGain (g u d : ℕ) : ℚ :=
  (1-(u:ℚ)/g)*((2*u).choose d:ℚ) + ((u:ℚ)/g)*((2*u-2).choose d:ℚ)

def doubleGap (g u d : ℕ) : ℚ :=
  ((2*u).choose d:ℚ)*(misses g)^d-doubleGain g u d

private theorem doubleGain_convolution (g u v d : ℕ) :
    TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, doubleGain g u ij.1*singleGain g v ij.2 := by
  have ha (i : Bool) : 2*i.toNat≤2*u ∨ bernMass g u i=0 := by
    cases i <;> by_cases hu : u=0 <;> simp [bernMass,hu] <;> omega
  have hb (i : Bool) : i.toNat ≤ v ∨ bernMass g v i=0 := by
    cases i <;> by_cases hv : v=0 <;> simp [bernMass,hv] <;> omega
  rw [show TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, TopHinge.gain univ (bernMass g u) (fun i => 2*i.toNat) (2*u) ij.1 *
        TopHinge.gain univ (bernMass g v) Bool.toNat v ij.2 from
      gain_independent_layers _ _ _ _ _ _ _ ha hb]
  apply sum_congr rfl
  intro ij hij
  simp [TopHinge.gain,bernMass,doubleGain,singleGain]
  ring

theorem doubleGap_zero_one (g u d : ℕ) (hg : 0<g) (hd : d<2) : doubleGap g u d=0 := by
  by_cases hu : u=0
  · subst u
    interval_cases d <;> simp [doubleGap,doubleGain]
  have hu2 : 2≤2*u := by omega
  interval_cases d
  · unfold doubleGap doubleGain; simp
  · simp only [doubleGap,doubleGain,pow_one,Nat.choose_one_right,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub hu2]
    unfold misses hit
    field_simp
    ring

private theorem pascal_twice (m k : ℕ) :
    (m+2).choose (k+2)+m.choose k = m.choose (k+2)+2*(m+1).choose (k+1) := by
  simp only [Nat.choose_succ_succ,Nat.succ_eq_add_one]
  rw [show k+1+1=k+2 by omega]
  omega

theorem doubleGap_factor (g u d : ℕ) (hg : 0<g) (hd : 2≤d) :
    (g:ℚ)*(d.choose 2:ℚ)*doubleGap g u d =
      ((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*denseSlope g d-(d.choose 2:ℚ)) := by
  by_cases hu : u=0
  · subst u
    have H : Nat.choose 0 d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,H]
  have hu2 : 2≤2*u := by omega
  have hpas : ((2*u).choose d:ℚ) + ((2*u-2).choose (d-2):ℚ) =
      ((2*u-2).choose d:ℚ)+2*((2*u-1).choose (d-1):ℚ) := by
    have h := pascal_twice (2*u-2) (d-2)
    rw [show 2*u-2+2=2*u by omega,show d-2+2=d by omega,show 2*u-2+1=2*u-1 by omega,
      show d-2+1=d-1 by omega] at h
    exact_mod_cast h
  have hder : 2*(u:ℚ)*((2*u-1).choose (d-1):ℚ) = ((2*u).choose d:ℚ)*(d:ℚ) := by
    have h := Nat.add_one_mul_choose_eq (2*u-1) (d-1)
    rw [show 2*u-1+1=2*u by omega,show d-1+1=d by omega] at h
    exact_mod_cast h
  have hdelta : (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) =
      (d:ℚ)*((2*u).choose d:ℚ)-u*((2*u-2).choose (d-2):ℚ) := by
    linear_combination (u:ℚ)*hpas+hder
  have hstep : (g:ℚ)*doubleGap g u d = denseSlope g d*((2*u).choose d:ℚ) -
      u*((2*u-2).choose (d-2):ℚ) := by
    calc
      _ = (g:ℚ)*((misses g)^d-1)*((2*u).choose d:ℚ) +
        (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) := by
          unfold doubleGap doubleGain
          field_simp
          ring
      _ = _ := by rw [hdelta]; unfold denseSlope; ring
  have HC : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) = (u:ℚ)*(2*u-1)*((2*u-2).choose (d-2):ℚ) := by
    have h : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) =
      ((2*u).choose 2:ℚ)*((2*u-2).choose (d-2):ℚ) := by exact_mod_cast Nat.choose_mul (n:=2*u) hd
    have htwo := twice_choose (2*u) (by omega)
    push_cast at htwo
    rw [h]
    linear_combination ((2*u-2).choose (d-2):ℚ)*htwo/2
  linear_combination (d.choose 2:ℚ)*hstep+denseSlope g d*HC

/-- Pointwise convolution lifts the one-dimensional double-layer upper-set
comparison to the two independent layers of a complete q=0 component. -/
theorem joint_of_double {k g s b : ℕ} (hg : 2≤g)
    (hdbl : ∀ d, UpperMass (layerSupport k g s) (fun u=>layerWeight k g s u*doubleGap g u d)) :
    ComponentCertificate k g 0 s b := by
  intro d _ t ht hupper
  let U := layerSupport k g s
  let V := layerSupport k g b
  let W := layerWeight k g s
  let Z := layerWeight k g b
  let p := misses g
  have hW (u) : 0≤W u := by dsimp [W,layerWeight]; positivity
  have hZ (v) : 0≤Z v := by dsimp [Z,layerWeight]; positivity
  have hp := misses_nonneg g (by omega)
  have hg' : (0:ℚ)<g := by positivity
  have hOne (e) : UpperMass V (fun v=>Z v*((v.choose e:ℚ)*p^e)-Z v*singleGain g v e) := by
    intro T hT _
    exact sum_nonneg fun v _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (singleGain_le g v e (by omega)) (hZ _))
  have hD (e) : UpperMass U (fun u=>W u*(((2*u).choose e:ℚ)*p^e)-W u*doubleGain g u e) := by
    simpa only [doubleGap,mul_sub] using hdbl e
  let A (ij : ℕ × ℕ) (z : ℕ × ℕ) :=
    (W z.1*(((2*z.1).choose ij.1:ℚ)*p^ij.1))*(Z z.2*((z.2.choose ij.2:ℚ)*p^ij.2)) -
    (W z.1*doubleGain g z.1 ij.1)*(Z z.2*singleGain g z.2 ij.2)
  have hA (ij : ℕ × ℕ) : UpperMass (grid k g s b) (A ij) := by
    apply upperMass_product (hD _) (hOne _)
    · intro u hu
      have hgu : u≤g := (Finset.mem_filter.mp hu).2.1
      have huq : (u:ℚ)≤g := by exact_mod_cast hgu
      have h : 0≤1-(u:ℚ)/g := sub_nonneg.mpr ((div_le_one hg').mpr huq)
      apply mul_nonneg (hW u)
      unfold doubleGain
      positivity
    · intro v _
      exact mul_nonneg (hZ v) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
  have he (z : ℕ × ℕ) : gridWeight k g s b z * localGap g (totalSlots 0 g z.1 z.2) d 0 z.1 z.2 =
      ∑ ij∈antidiagonal d,A ij z := by
    rw [localGap,show totalSlots 0 g z.1 z.2=2*z.1+z.2 by simp [totalSlots],
      doubleGain_convolution,Nat.add_choose_eq,Nat.cast_sum,sum_mul,mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro ij hij
    have h := mem_antidiagonal.mp hij
    rw [←h,pow_add,Nat.cast_mul]
    dsimp [A,W,Z,p,gridWeight]
    ring
  simp_rw [he]
  rw [sum_comm]
  exact sum_nonneg fun ij _ => hA ij t ht hupper

#print axioms doubleGap_factor
#print axioms joint_of_double
end MO121687.Full
