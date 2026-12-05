import Mathlib

namespace MidpointQuartic.Planar

abbrev Vec := ℝ × ℝ

structure Cubic where
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ

instance : Zero Cubic := ⟨⟨0, 0, 0, 0⟩⟩

/-- Raised-index multiplication for the symmetric cubic (p,q,r,s). -/
def product (C : Cubic) (u v : Vec) : Vec :=
  (C.p*u.1*v.1 + C.q*(u.1*v.2 + u.2*v.1) + C.r*u.2*v.2,
   C.q*u.1*v.1 + C.r*(u.1*v.2 + u.2*v.1) + C.s*u.2*v.2)

def jet (A B : Cubic) (e : Vec) : Cubic :=
  ⟨e.1*A.p + e.2*B.p, e.1*A.q + e.2*B.q,
   e.1*A.r + e.2*B.r, e.1*A.s + e.2*B.s⟩

/-- The actual three contractions in the vector-valued quartic midpoint equation. -/
def obstruction (C A B : Cubic) (z : Vec) : Vec :=
  let w := product C z z
  let j := jet A B z
  let u := product C z (product j z z)
  let v := product (jet A B w) z z
  let k := product j z w
  (2*u.1 + 5*v.1 - 4*k.1, 2*u.2 + 5*v.2 - 4*k.2)

private theorem quartic_coefficients {a b c d e : ℝ}
    (h : ∀ t : ℝ, a + b*t + c*t^2 + d*t^3 + e*t^4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  norm_num at h0 h1 hm1 h2 hm2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

structure Rows (b c : ℝ) (A B : Cubic) : Prop where
  row0 : 3*A.p = 0
  row1 : (10-6*b)*A.q+(10*b-2)*B.p = 0
  row2 : b*A.p-4*c*A.q+(7-4*b)*A.r+5*c*B.p+14*b*B.q = 0
  row3 : 6*b*A.q-4*c*A.r+2*b*A.s-4*b*B.p+6*c*B.q+(2+6*b)*B.r = 0
  row4 : 5*b*A.r-4*b*B.q+c*B.r+2*b*B.s = 0
  row5 : (1+2*b)*A.q = 0
  row6 : 2*b*A.p+2*c*A.q+(6-4*b)*A.r+(12*b-4)*B.q = 0
  row7 : 5*b*A.q+(5-6*b)*A.s+2*b*B.p+7*c*B.q+(16*b-4)*B.r = 0
  row8 : 8*b*A.r-2*c*A.s+10*c*B.r+4*b*B.s = 0
  row9 : 5*b*A.s-2*b*B.r+3*c*B.s = 0

/-- Normalize only the value of the cubic. Both derivative cubics remain arbitrary. -/
theorem rows_of_obstruction (b c : ℝ) (A B : Cubic)
    (h : ∀ z, obstruction ⟨1,0,b,c⟩ A B z = 0) : Rows b c A B := by
  have h0 (t : ℝ) : (3*A.p) + ((10-6*b)*A.q+(10*b-2)*B.p)*t + (b*A.p-4*c*A.q+(7-4*b)*A.r+5*c*B.p+14*b*B.q)*t^2 + (6*b*A.q-4*c*A.r+2*b*A.s-4*b*B.p+6*c*B.q+(2+6*b)*B.r)*t^3 + (5*b*A.r-4*b*B.q+c*B.r+2*b*B.s)*t^4 = 0 := by
    calc
      _ = (obstruction ⟨1,0,b,c⟩ A B (1,t)).1 := by
        dsimp [obstruction, product, jet]
        ring
      _ = 0 := congrArg Prod.fst (h (1,t))
  have h1 (t : ℝ) : ((1+2*b)*A.q) + (2*b*A.p+2*c*A.q+(6-4*b)*A.r+(12*b-4)*B.q)*t + (5*b*A.q+(5-6*b)*A.s+2*b*B.p+7*c*B.q+(16*b-4)*B.r)*t^2 + (8*b*A.r-2*c*A.s+10*c*B.r+4*b*B.s)*t^3 + (5*b*A.s-2*b*B.r+3*c*B.s)*t^4 = 0 := by
    calc
      _ = (obstruction ⟨1,0,b,c⟩ A B (1,t)).2 := by
        dsimp [obstruction, product, jet]
        ring
      _ = 0 := congrArg Prod.snd (h (1,t))
  obtain ⟨r0,r1,r2,r3,r4⟩ := quartic_coefficients h0
  obtain ⟨r5,r6,r7,r8,r9⟩ := quartic_coefficients h1
  exact ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9⟩

set_option maxHeartbeats 1500000 in
/-- Classification of every real first jet at a normalized extremal binary cubic.
Only the pure cube and the orthogonal double-factor orbit can have nonzero kernel. -/
theorem normalized_binary_kernel {b c : ℝ} (lo : -1 ≤ b) (hi : b ≤ 1/2)
    (A B : Cubic) (condition : ∀ z, obstruction ⟨1,0,b,c⟩ A B z = 0) :
    (A = 0 ∧ B = 0) ∨ (b = 0 ∧ c = 0) ∨ (b = -(1/2) ∧ 2*c^2 = 1) := by
  by_cases pure : b = 0 ∧ c = 0
  · exact Or.inr (Or.inl pure)
  by_cases doubleRoot : b = -(1/2) ∧ 2*c^2 = 1
  · exact Or.inr (Or.inr doubleRoot)
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := rows_of_obstruction b c A B condition
  clear condition
  rcases A with ⟨a0,a1,a2,a3⟩
  rcases B with ⟨b0,b1,b2,b3⟩
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have za0 : a0 = 0 := by linarith only [h0]
  subst a0
  have za1 : a1 = 0 := by
    by_cases half : b = -(1/2)
    · subst b
      have first : (459*c*(1-2*c^2))*a1 = 0 := by
        linear_combination ((458) * c + (-440) * c^3) * h1 +
          (308 + (-616) * c^2) * h2 +
          ((952) * c) * h3 +
          (-952) * h4 +
          (-406 + (1169) * c^2) * h6 +
          ((238) * c) * h7 +
          (476) * h8
      by_cases cz : c = 0
      · have second : (14739-45186*c^2+31416*c^4)*a1 = 0 := by
          linear_combination (3230 + (-22000) * c^2 + (16800) * c^4) * h1 +
          ((-16520) * c + (23520) * c^3) * h2 +
          (10472 + (-39984) * c^2) * h3 +
          ((16681) * c + (-46452) * c^3) * h6 +
          (-1666 + (-8568) * c^2) * h7 +
          ((-14280) * c) * h8 +
          (-9520) * h9
        subst c
        norm_num at second
        linarith only [second]
      · have hz : 1-2*c^2 ≠ 0 := by
          intro h
          exact doubleRoot ⟨rfl, by linarith only [h]⟩
        exact (mul_eq_zero.mp first).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) cz) hz)
    · apply (mul_eq_zero.mp h5).resolve_left
      intro k
      apply half
      linarith only [k]
  subst a1
  have zb0 : b0 = 0 := by
    by_cases fifth : b = 1/5
    · subst b
      have eliminant : (10752+305760*c^2+427000*c^4)*b0 = 0 := by
        linear_combination (-4032 + (-371700) * c^2 + (-398125) * c^4) * h3 +
          ((327040) * c + (-2866500) * c^3) * h4 +
          (-9984 + (441200) * c^2 + (-40000) * c^4 + (437500) * c^6) * h5 +
          ((-96320) * c + (131250) * c^3 + (-306250) * c^5) * h6 +
          (18816 + (21000) * c^2 + (271250) * c^4) * h7 +
          ((98560) * c + (435750) * c^3) * h8 +
          (-69888 + (266000) * c^2) * h9
      have pos : 0 < 10752+305760*c^2+427000*c^4 := by positivity
      exact (mul_eq_zero.mp eliminant).resolve_left pos.ne'
    · have k : (10*b-2)*b0 = 0 := by linear_combination h1
      apply (mul_eq_zero.mp k).resolve_left
      intro zero
      apply fifth
      linarith only [zero]
  subst b0
  have pivot : 8*b^2+16*b-28 ≠ 0 := by
    have s := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ b + 5/2 by linarith only [lo])
    nlinarith only [s]
  have k1 : (8*b^2+16*b-28)*a2 = 0 := by
    linear_combination (12*b-4)*h2 - (14*b)*h6
  have k2 : (8*b^2+16*b-28)*b1 = 0 := by
    linear_combination (7-4*b)*h6 - (6-4*b)*h2
  have za2 := (mul_eq_zero.mp k1).resolve_left pivot
  have zb1 := (mul_eq_zero.mp k2).resolve_left pivot
  subst a2
  subst b1
  have rest : a3 = 0 ∧ b2 = 0 ∧ b3 = 0 := by
    by_cases bz : b = 0
    · subst b
      have nc : c ≠ 0 := fun h ↦ pure ⟨rfl,h⟩
      have k : c*b2 = 0 := by linear_combination h4
      have z2 := (mul_eq_zero.mp k).resolve_left nc
      subst b2
      have k3 : (3*c)*b3 = 0 := by linear_combination h9
      exact ⟨by linarith only [h7], rfl,
        (mul_eq_zero.mp k3).resolve_left (mul_ne_zero (by norm_num) nc)⟩
    · have factor : 2*b ≠ 0 := mul_ne_zero (by norm_num) bz
      by_cases cz : c = 0
      · subst c
        have k3 : (2*b)*b3 = 0 := by linear_combination h4
        have z3 := (mul_eq_zero.mp k3).resolve_left factor
        subst b3
        have mult : b*(5*a3-2*b2) = 0 := by linear_combination h9
        have rel := (mul_eq_zero.mp mult).resolve_left bz
        have z2 : b2 = 0 := by
          linear_combination (1/3)*h3 - (1/6)*h7 - ((2*b-1)/6)*rel
        exact ⟨by linarith only [rel,z2], z2, rfl⟩
      · have h : (2*c)*(4*b2-a3) = 0 := by linear_combination h8-2*h4
        have rel := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) cz)
        have k : (16-8*b)*b2 = 0 := by
          linear_combination h7+(5-6*b)*rel
        have nn : 16-8*b ≠ 0 := by linarith only [hi]
        have z2 := (mul_eq_zero.mp k).resolve_left nn
        have z3 : (2*b)*b3 = 0 := by linear_combination h4-c*z2
        exact ⟨by linarith only [rel,z2], z2, (mul_eq_zero.mp z3).resolve_left factor⟩
  obtain ⟨za3,zb2,zb3⟩ := rest
  subst a3
  subst b2
  subst b3
  exact Or.inl ⟨rfl,rfl⟩


/-- The derivative transverse to the singular-cubic orbit kills its only jet kernel. -/
theorem pure_cube_tangent (A B : Cubic)
    (h : ∀ z, obstruction ⟨1,0,0,0⟩ A B z = 0) (tangent : B.s = 0) : A = 0 ∧ B = 0 := by
  have h0 (t : ℝ) : ((3 : ℝ)*A.p) + ((10 : ℝ)*A.q + (-2 : ℝ)*B.p)*t + ((7 : ℝ)*A.r)*t^2 + ((2 : ℝ)*B.r)*t^3 + (0)*t^4 = 0 := by
    calc
      _ = (obstruction ⟨1,0,0,0⟩ A B (1,t)).1 := by
        dsimp [obstruction, product, jet]
        ring
      _ = 0 := congrArg Prod.fst (h (1,t))
  have h1 (t : ℝ) : ((1 : ℝ)*A.q) + ((6 : ℝ)*A.r + (-4 : ℝ)*B.q)*t + ((5 : ℝ)*A.s + (-4 : ℝ)*B.r)*t^2 + (0)*t^3 + (0)*t^4 = 0 := by
    calc
      _ = (obstruction ⟨1,0,0,0⟩ A B (1,t)).2 := by
        dsimp [obstruction, product, jet]
        ring
      _ = 0 := congrArg Prod.snd (h (1,t))
  obtain ⟨r0,r1,r2,r3,r4⟩ := quartic_coefficients h0
  obtain ⟨r5,r6,r7,r8,r9⟩ := quartic_coefficients h1
  clear h0 h1 h
  rcases A with ⟨a0,a1,a2,a3⟩
  rcases B with ⟨b0,b1,b2,b3⟩
  dsimp only at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 tangent
  have za0 : a0 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have za1 : a1 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have za2 : a2 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have za3 : a3 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have zb0 : b0 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have zb1 : b1 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have zb2 : b2 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  subst_vars
  exact ⟨rfl,rfl⟩

/-- The derivative transverse to the singular-cubic orbit kills its only jet kernel. -/
theorem orthogonal_double_tangent (A B : Cubic)
    (h : ∀ z, obstruction ⟨0,1,0,0⟩ A B z = 0) (tangent : B.s = 0) : A = 0 ∧ B = 0 := by
  have h0 (t : ℝ) : ((-2 : ℝ)*A.q + (5 : ℝ)*B.p) + ((4 : ℝ)*A.p + (8 : ℝ)*B.q)*t + ((16 : ℝ)*A.q + (2 : ℝ)*A.s + (-6 : ℝ)*B.p + (5 : ℝ)*B.r)*t^2 + ((12 : ℝ)*A.r + (-4 : ℝ)*B.q + (2 : ℝ)*B.s)*t^3 + ((2 : ℝ)*B.r)*t^4 = 0 := by
    calc
      _ = (obstruction ⟨0,1,0,0⟩ A B (1,t)).1 := by
        dsimp [obstruction, product, jet]
        ring
      _ = 0 := congrArg Prod.fst (h (1,t))
  have h1 (t : ℝ) : ((2 : ℝ)*A.p + (-4 : ℝ)*A.r + (5 : ℝ)*B.q) + ((6 : ℝ)*A.q + (-4 : ℝ)*A.s + (2 : ℝ)*B.p + (6 : ℝ)*B.r)*t + ((14 : ℝ)*A.r + (-4 : ℝ)*B.q + (1 : ℝ)*B.s)*t^2 + ((10 : ℝ)*A.s + (-6 : ℝ)*B.r)*t^3 + (0)*t^4 = 0 := by
    calc
      _ = (obstruction ⟨0,1,0,0⟩ A B (1,t)).2 := by
        dsimp [obstruction, product, jet]
        ring
      _ = 0 := congrArg Prod.snd (h (1,t))
  obtain ⟨r0,r1,r2,r3,r4⟩ := quartic_coefficients h0
  obtain ⟨r5,r6,r7,r8,r9⟩ := quartic_coefficients h1
  clear h0 h1 h
  rcases A with ⟨a0,a1,a2,a3⟩
  rcases B with ⟨b0,b1,b2,b3⟩
  dsimp only at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 tangent
  have za0 : a0 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have za1 : a1 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have za2 : a2 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have za3 : a3 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have zb0 : b0 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have zb1 : b1 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  have zb2 : b2 = 0 := by linarith only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,tangent]
  subst_vars
  exact ⟨rfl,rfl⟩

/-- Two polynomial equations satisfied in every fixed frame on the singular cubic orbits. -/
def orbitTest (p q r s : ℝ) :=
  (p^2 + 3*q^2 + 3*r^2 + s^2 - 3*((p+r)^2 + (q+s)^2)) * (p*s-q*r)

def discriminant (p q r s : ℝ) :=
  81*q^2*r^2 - 108*p*r^3 - 108*q^3*s - 27*p^2*s^2 + 162*p*q*r*s

theorem pure_orbit_vanishes (l m k : ℝ) :
    orbitTest (k*l^3) (k*l^2*m) (k*l*m^2) (k*m^3) = 0 ∧
    discriminant (k*l^3) (k*l^2*m) (k*l*m^2) (k*m^3) = 0 := by
  constructor <;> simp only [orbitTest, discriminant] <;> ring

theorem double_orbit_vanishes (l m k : ℝ) :
    let p := -k*l^2*m
    let q := k*(l^3-2*l*m^2)/3
    let r := k*(2*l^2*m-m^3)/3
    let s := k*l*m^2
    orbitTest p q r s = 0 ∧ discriminant p q r s = 0 := by
  dsimp [orbitTest,discriminant]
  constructor <;> ring

/-- Differentiate the two orbit equations along genuine differentiable coefficient curves. -/
theorem orbitTest_derivative_at_pure {p q r s : ℝ → ℝ} {P Q R S t : ℝ}
    (dp : HasDerivAt p P t) (dq : HasDerivAt q Q t)
    (dr : HasDerivAt r R t) (ds : HasDerivAt s S t)
    (vp : p t = 1) (vq : q t = 0) (vr : r t = 0) (vs : s t = 0) :
    HasDerivAt (fun x ↦ orbitTest (p x) (q x) (r x) (s x)) (-2*S) t := by
  have u := ((((dp.pow 2).add ((dq.pow 2).const_mul 3)).add
    ((dr.pow 2).const_mul 3)).add (ds.pow 2))
  have v := (((dp.add dr).pow 2).add ((dq.add ds).pow 2)).const_mul 3
  have w := (dp.mul ds).sub (dq.mul dr)
  convert (u.sub v).mul w using 1 <;>
    first | rfl | (ext x <;> simp [orbitTest] <;> ring) | (simp [vp, vq, vr, vs, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] <;> ring) | ring

theorem discriminant_derivative_at_double {p q r s : ℝ → ℝ} {P Q R S t : ℝ}
    (dp : HasDerivAt p P t) (dq : HasDerivAt q Q t)
    (dr : HasDerivAt r R t) (ds : HasDerivAt s S t)
    (vp : p t = 0) (vq : q t = 1) (vr : r t = 0) (vs : s t = 0) :
    HasDerivAt (fun x ↦ discriminant (p x) (q x) (r x) (s x)) (-108*S) t := by
  have t1 := ((dq.pow 2).const_mul 81).mul (dr.pow 2)
  have t2 := (dp.const_mul 108).mul (dr.pow 3)
  have t3 := ((dq.pow 3).const_mul 108).mul ds
  have t4 := ((dp.pow 2).const_mul 27).mul (ds.pow 2)
  have t5 := (((dp.const_mul 162).mul dq).mul dr).mul ds
  convert ((((t1.sub t2).sub t3).sub t4).add t5) using 1 <;>
    first | rfl | (ext x <;> simp [discriminant] <;> ring) | (simp [vp, vq, vr, vs, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] <;> ring) | ring

open Filter in
theorem pure_curve_jet_zero (A B : Cubic) (obstruct : ∀ z, obstruction ⟨1,0,0,0⟩ A B z = 0)
    {p q r s : ℝ → ℝ} {t : ℝ}
    (dp : HasDerivAt p B.p t) (dq : HasDerivAt q B.q t)
    (dr : HasDerivAt r B.r t) (ds : HasDerivAt s B.s t)
    (vp : p t = 1) (vq : q t = 0) (vr : r t = 0) (vs : s t = 0)
    (localOrbit : (fun x ↦ orbitTest (p x) (q x) (r x) (s x)) =ᶠ[nhds t] fun _ ↦ 0) :
    A = 0 ∧ B = 0 := by
  have h := orbitTest_derivative_at_pure dp dq dr ds vp vq vr vs
  have z := h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq localOrbit)
  exact pure_cube_tangent A B obstruct (by linarith only [z])

open Filter in
theorem double_curve_jet_zero (A B : Cubic) (obstruct : ∀ z, obstruction ⟨0,1,0,0⟩ A B z = 0)
    {p q r s : ℝ → ℝ} {t : ℝ}
    (dp : HasDerivAt p B.p t) (dq : HasDerivAt q B.q t)
    (dr : HasDerivAt r B.r t) (ds : HasDerivAt s B.s t)
    (vp : p t = 0) (vq : q t = 1) (vr : r t = 0) (vs : s t = 0)
    (localOrbit : (fun x ↦ discriminant (p x) (q x) (r x) (s x)) =ᶠ[nhds t] fun _ ↦ 0) :
    A = 0 ∧ B = 0 := by
  have h := discriminant_derivative_at_double dp dq dr ds vp vq vr vs
  have z := h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq localOrbit)
  exact orthogonal_double_tangent A B obstruct (by linarith only [z])

end MidpointQuartic.Planar
