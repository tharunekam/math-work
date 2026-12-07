import Mathlib
import CircleSlope

open Filter Set
open scoped Topology

namespace Erdos132.CircleCalculus

noncomputable section

def argument (A b x : ℝ) := A + b * Real.cos x
def angle (A b x : ℝ) := Real.arccos (argument A b x)
def speed (A b x : ℝ) := b * Real.sin x / Real.sqrt (1 - (argument A b x)^2)
def numerator (A b c : ℝ) := b * (-A*b*c^2 + (1-A^2-b^2)*c - A*b)

theorem argument_derivative (A b x : ℝ) :
    HasDerivAt (argument A b) (b * (-Real.sin x)) x :=
  HasDerivAt.const_add A (HasDerivAt.const_mul b (Real.hasDerivAt_cos x))

private theorem radicand_pos {q : ℝ} (hlo : -1 < q) (hhi : q < 1) : 0 < 1-q^2 := by
  nlinarith [mul_pos (show 0 < 1-q by linarith) (show 0 < 1+q by linarith)]

theorem angle_derivative (A b x : ℝ) (hlo : -1 < argument A b x)
    (hhi : argument A b x < 1) : HasDerivAt (angle A b) (speed A b x) x := by
  have hh := (Real.hasDerivAt_arccos hlo.ne' hhi.ne).comp x (argument_derivative A b x)
  convert hh using 1 <;> simp [angle, Function.comp_def, speed, div_eq_mul_inv] <;> ring

private theorem simplify_second (A b c s r : ℝ) (nonzero : r ≠ 0)
    (rad : r^2 = 1-(A+b*c)^2) (trig : s^2+c^2=1) :
    (b*c*r - b*s*(2*b*(A+b*c)*s/(2*r)))/r^2 = numerator A b c/r^3 := by
  calc
    _ = b*(c*r^2-b*(A+b*c)*s^2)/r^3 := by field_simp [nonzero] <;> ring
    _ = _ := by
      rw [rad, show s^2 = 1-c^2 by linarith]
      unfold numerator
      ring

theorem speed_derivative (A b x : ℝ) (hlo : -1 < argument A b x)
    (hhi : argument A b x < 1) :
    HasDerivAt (speed A b)
      (numerator A b (Real.cos x) / (Real.sqrt (1-(argument A b x)^2))^3) x := by
  have positive := radicand_pos hlo hhi
  have rootpos := Real.sqrt_pos.2 positive
  have hd : HasDerivAt (fun t => 1-(argument A b t)^2)
      (2*b*argument A b x*Real.sin x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub ((argument_derivative A b x).pow 2) using 1 <;>
      simp <;> ring
  have quotient := (HasDerivAt.const_mul b (Real.hasDerivAt_sin x)).div
    (hd.sqrt positive.ne') rootpos.ne'
  have algebra := simplify_second A b (Real.cos x) (Real.sin x)
    (Real.sqrt (1-(argument A b x)^2)) rootpos.ne' (Real.sq_sqrt positive.le)
    (Real.sin_sq_add_cos_sq x)
  change HasDerivAt (speed A b) _ x
  rw [← algebra]
  exact quotient

theorem angle_second_derivative (A b x : ℝ) (hlo : -1 < argument A b x)
    (hhi : argument A b x < 1) :
    deriv (deriv (angle A b)) x =
      numerator A b (Real.cos x) / (Real.sqrt (1-(argument A b x)^2))^3 := by
  have c : Continuous (argument A b) := by unfold argument; fun_prop
  have reg : IsOpen ((argument A b) ⁻¹' Set.Ioo (-1) 1) := isOpen_Ioo.preimage c
  have hx : x ∈ ((argument A b) ⁻¹' Set.Ioo (-1) 1) := ⟨hlo,hhi⟩
  have same : deriv (angle A b) =ᶠ[𝓝 x] speed A b := by
    filter_upwards [reg.mem_nhds hx] with y hy
    exact (angle_derivative A b y hy.1 hy.2).deriv
  exact same.deriv_eq.trans (speed_derivative A b x hlo hhi).deriv

theorem physical_numerator (b c : ℝ) :
    numerator ((1-b^2)/2) b c =
      b*((1-b^2)/2)*(-b*c^2+(2-(1-b^2)/2)*c-b) := by unfold numerator; ring

theorem outer_second_positive (b x : ℝ) (h1 : 1 < b) (h3 : b < 3)
    (hlo : -1 < argument ((1-b^2)/2) b x) (hhi : argument ((1-b^2)/2) b x < 1) :
    0 < deriv (deriv (angle ((1-b^2)/2) b)) x := by
  rw [angle_second_derivative _ _ _ hlo hhi, physical_numerator]
  have hb : 0 < b := by linarith
  have one : 0 < b^2-1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < b+1 by linarith)]
  have nine : b^2-9<0 := by nlinarith [mul_pos (sub_pos.mpr h3) (show 0 < b+3 by linarith)]
  have discr : (2-(1-b^2)/2)^2-4*b^2<0 := by
    have factor : (2-(1-b^2)/2)^2-4*b^2=(b^2-1)*(b^2-9)/4 := by ring
    rw [factor]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg one nine) (by norm_num)
  let c := Real.cos x
  have square : 4*b*(-b*c^2+(2-(1-b^2)/2)*c-b) =
      ((2-(1-b^2)/2)^2-4*b^2)-(2*b*c-(2-(1-b^2)/2))^2 := by ring
  have hnegative : 4*b*(-b*c^2+(2-(1-b^2)/2)*c-b)<0 := by
    rw [square]
    linarith [sq_nonneg (2*b*c-(2-(1-b^2)/2))]
  have fneg : -b*c^2+(2-(1-b^2)/2)*c-b<0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (by positivity : 0≤4*b) h)) hnegative
  have left : b*((1-b^2)/2)<0 := mul_neg_of_pos_of_neg hb (by linarith)
  exact div_pos (mul_pos_of_neg_of_neg left fneg)
    (pow_pos (Real.sqrt_pos.2 (radicand_pos hlo hhi)) 3)

theorem outer_strict_convex (b : ℝ) (D : Set ℝ) (hD : Convex ℝ D)
    (h1 : 1 < b) (h3 : b < 3)
    (regular : ∀ x ∈ interior D, argument ((1-b^2)/2) b x ∈ Set.Ioo (-1) 1) :
    StrictConvexOn ℝ D (angle ((1-b^2)/2) b) := by
  apply strictConvexOn_of_deriv2_pos hD
  · exact (Real.continuous_arccos.comp (show Continuous (argument ((1-b^2)/2) b) by
        unfold argument; fun_prop)).continuousOn
  · intro x hx
    exact outer_second_positive b x h1 h3 (regular x hx).1 (regular x hx).2

theorem inner_regular (b x : ℝ) (hb : 0 < b) (h1 : b < 1) :
    argument ((1-b^2)/2) b x ∈ Set.Ioo (-1) 1 := by
  have hc := Real.cos_le_one x
  have hl := Real.neg_one_le_cos x
  have left := mul_pos (show 0 < 1-b by linarith) (show 0 < b+3 by linarith)
  have right := mul_pos (show 0 < 1-b by linarith) (show 0 < 1-b by linarith)
  constructor <;> unfold argument
  · nlinarith [mul_nonneg hb.le (show 0 ≤ 1+Real.cos x by linarith)]
  · nlinarith [mul_nonneg hb.le (show 0 ≤ 1-Real.cos x by linarith)]

theorem inner_speed_lt (b x : ℝ) (hb : 0 < b) (h1 : b < 1) :
    |speed ((1-b^2)/2) b x| < 1 := by
  let q := argument ((1-b^2)/2) b x
  have reg := inner_regular b x hb h1
  have pos : 0 < 1-q^2 := radicand_pos reg.1 reg.2
  have root : 0 < Real.sqrt (1-q^2) := Real.sqrt_pos.2 pos
  have hgap := Erdos132.CircleSlope.inner_derivative_gap b (Real.cos x) hb h1 (Real.cos_le_one x)
  have trig : (Real.sin x)^2 = 1-(Real.cos x)^2 := by linarith [Real.sin_sq_add_cos_sq x]
  have ls : (b*Real.sin x)^2 < 1-q^2 := by
    rw [mul_pow, trig]
    dsimp [q, argument]
    linarith
  have bound : |b*Real.sin x| < Real.sqrt (1-q^2) := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [sq_abs, Real.sq_sqrt pos.le]
  change |(b*Real.sin x)/Real.sqrt (1-q^2)| < 1
  rw [abs_div, abs_of_pos root]
  apply (div_lt_iff₀ root).2
  simpa using bound

theorem inner_secant_lt (b x y : ℝ) (hb : 0 < b) (h1 : b < 1) (hxy : x < y) :
    |angle ((1-b^2)/2) b y - angle ((1-b^2)/2) b x| < y-x := by
  let A := (1-b^2)/2
  have hcont : Continuous (angle A b) :=
    Real.continuous_arccos.comp (show Continuous (argument A b) by unfold argument; fun_prop)
  obtain ⟨c,_hc,hc⟩ := exists_hasDerivAt_eq_slope (angle A b) (speed A b) hxy
    hcont.continuousOn (fun z _ => angle_derivative A b z
      (inner_regular b z hb h1).1 (inner_regular b z hb h1).2)
  have sp : |speed A b c| < 1 := inner_speed_lt b c hb h1
  have delta : 0 < y-x := sub_pos.mpr hxy
  rw [hc, abs_div, abs_of_pos delta] at sp
  simpa using (div_lt_iff₀ delta).mp sp

#print axioms outer_strict_convex
#print axioms inner_regular
#print axioms inner_speed_lt
#print axioms inner_secant_lt

#print axioms angle_derivative
#print axioms speed_derivative
#print axioms angle_second_derivative
#print axioms physical_numerator
#print axioms outer_second_positive

end

end Erdos132.CircleCalculus
