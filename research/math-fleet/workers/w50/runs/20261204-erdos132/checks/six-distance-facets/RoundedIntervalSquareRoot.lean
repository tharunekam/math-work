import RoundedIntervalArithmetic

namespace Erdos132.RoundedInterval

private theorem squaring {a b : ℝ} (a0 : 0≤a) (ab : a≤b) : a*a≤b*b := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ab) (add_nonneg a0 (a0.trans ab))]

private theorem unsquare {a b : ℝ} (b0 : 0≤b) (h : a*a≤b*b) : a≤b := by
  by_contra! ba
  have hpos := mul_pos (sub_pos.mpr ba) (add_pos_of_pos_of_nonneg (b0.trans_lt ba) b0)
  nlinarith only [h,hpos]

theorem sq_rep {D : Int} {a : Box} {x : ℝ} (hD : 0<D) (ha : Rep D a x)
    (ok : (sq D a).ok=true) : Rep D (sq D a) (x^2) := by
  let o:=sq D a
  let l:=lower a
  let u:=upper a
  have h : (if 0≤l then D*lower o≤l*l else if u≤0 then D*lower o≤u*u else lower o≤0) ∧
      l*l≤D*upper o ∧ u*u≤D*upper o := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have pos : (0:ℝ)<D := by exact_mod_cast hD
  have hl : (l:ℝ)≤D*x := ha.1
  have hu : (D:ℝ)*x≤u := ha.2
  have low : (D:ℝ)*lower o ≤ (D*x)*(D*x) := by
    by_cases lp : 0≤l
    · have li : D*lower o≤l*l := by simpa only [if_pos lp] using h.1
      have lr : (D:ℝ)*lower o≤(l:ℝ)*l := by exact_mod_cast li
      exact lr.trans (squaring (by exact_mod_cast lp) hl)
    · by_cases un : u≤0
      · have ui : D*lower o≤u*u := by simpa only [if_neg lp,if_pos un] using h.1
        have ur : (D:ℝ)*lower o≤(u:ℝ)*u := by exact_mod_cast ui
        have up : (u:ℝ)≤0 := by exact_mod_cast un
        have result:=squaring (neg_nonneg.mpr up) (neg_le_neg hu)
        nlinarith only [ur,result]
      · have li : lower o≤0 := by simpa only [if_neg lp,if_neg un] using h.1
        have lr : (lower o:ℝ)≤0 := by exact_mod_cast li
        exact (mul_nonpos_of_nonneg_of_nonpos pos.le lr).trans (mul_self_nonneg _)
  have high : (D*x)*(D*x) ≤ (D:ℝ)*upper o := by
    rcases le_total 0 ((D:ℝ)*x) with xp|xn
    · have ur : (u:ℝ)*u≤(D:ℝ)*upper o := by exact_mod_cast h.2.2
      exact (squaring xp hu).trans ur
    · have lr : (l:ℝ)*l≤(D:ℝ)*upper o := by exact_mod_cast h.2.1
      have result:=squaring (neg_nonneg.mpr xn) (neg_le_neg hl)
      nlinarith only [result,lr]
  constructor
  · apply (mul_le_mul_left pos).mp
    calc
      (D:ℝ)*lower o ≤ (D*x)*(D*x) := low
      _ = D*(D*x^2) := by ring
  · apply (mul_le_mul_left pos).mp
    calc
      (D:ℝ)*(D*x^2) = (D*x)*(D*x) := by ring
      _ ≤ D*upper o := high

theorem root_rep {D : Int} {a : Box} {x : ℝ} (hD : 0<D) (ha : Rep D a x)
    (nonneg : 0≤x) (ok : (root D a).ok=true) : Rep D (root D a) (Real.sqrt x) := by
  let o:=root D a
  have h : 0≤lower o ∧ (lower o=0 ∨ lower o*lower o≤D*lower a) ∧
      0≤upper o ∧ D*upper a≤upper o*upper o := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have pos : (0:ℝ)<D := by exact_mod_cast hD
  have qp := mul_nonneg pos.le (Real.sqrt_nonneg x)
  have id : ((D:ℝ)*Real.sqrt x)*(D*Real.sqrt x)=D*(D*x) := by
    calc
      _=(D:ℝ)*(D*(Real.sqrt x)^2) := by ring
      _=_ := by rw [Real.sq_sqrt nonneg]
  constructor
  · rcases h.2.1 with hz|hl
    · change (lower o:ℝ)≤D*Real.sqrt x
      simpa only [hz,Int.cast_zero] using qp
    · have lr : (lower o:ℝ)*lower o≤(D:ℝ)*lower a := by exact_mod_cast hl
      apply unsquare qp
      rw [id]
      exact lr.trans (mul_le_mul_of_nonneg_left ha.1 pos.le)
  · have ur : (D:ℝ)*upper a≤(upper o:ℝ)*upper o := by exact_mod_cast h.2.2.2
    have up : (0:ℝ)≤upper o := by exact_mod_cast h.2.2.1
    apply unsquare up
    rw [id]
    exact (mul_le_mul_of_nonneg_left ha.2 pos.le).trans ur

theorem symmetricRoot_rep {D : Int} {a : Box} {y : ℝ} (hD : 0<D) (ha : Rep D a (y^2))
    (ok : (symmetricRoot D a).ok=true) : Rep D (symmetricRoot D a) y := by
  have h := (root_rep hD ha (sq_nonneg y) ok).2
  rw [Real.sqrt_sq_eq_abs] at h
  have nn : (0:ℝ)≤D := (by exact_mod_cast hD : (0:ℝ)<D).le
  have ah : |(D:ℝ)*y|≤upper (root D a) := by simpa only [abs_mul,abs_of_nonneg nn] using h
  change (↑(-upper (root D a)) : ℝ) ≤ D*y ∧ D*y ≤ (upper (root D a):ℝ)
  simpa only [Int.cast_neg] using abs_le.mp ah

theorem disjoint_false {D : Int} {a b : Box} {x : ℝ} (ha : Rep D a x) (hb : Rep D b x) :
    disjoint a b = false := by
  apply decide_eq_false
  rintro (ab|ba)
  · have h : (upper a : ℝ)<lower b := by exact_mod_cast ab
    exact (not_lt_of_ge (hb.1.trans ha.2)) h
  · have h : (upper b : ℝ)<lower a := by exact_mod_cast ba
    exact (not_lt_of_ge (ha.1.trans hb.2)) h

theorem nearCenter_rep {D q t c : Int} {a : Box} {x : ℝ} (hd : 0<D) (hq : 0<q)
    (ha : Rep D a x) (ok : nearCenter D q t c a=true) :
    (c:ℝ)-t ≤ q*x ∧ q*x ≤ (c:ℝ)+t := by
  have hi : (c-t)*D≤lower a*q ∧ upper a*q≤(c+t)*D := of_decide_eq_true ok
  have hr : ((c:ℝ)-t)*D≤(lower a:ℝ)*q ∧ (upper a:ℝ)*q≤((c:ℝ)+t)*D := by exact_mod_cast hi
  have dp : (0:ℝ)<D := by exact_mod_cast hd
  have qp : (0:ℝ)≤q := (by exact_mod_cast hq : (0:ℝ)<q).le
  constructor
  · apply (mul_le_mul_right dp).mp
    calc
      ((c:ℝ)-t)*D≤(lower a:ℝ)*q := hr.1
      _≤(D*x)*q := mul_le_mul_of_nonneg_right ha.1 qp
      _=(q*x)*D := by ring
  · apply (mul_le_mul_right dp).mp
    calc
      (q*x)*D=(D*x)*q := by ring
      _≤(upper a:ℝ)*q := mul_le_mul_of_nonneg_right ha.2 qp
      _≤((c:ℝ)+t)*D := hr.2

end Erdos132.RoundedInterval
#print axioms Erdos132.RoundedInterval.sq_rep
#print axioms Erdos132.RoundedInterval.root_rep
#print axioms Erdos132.RoundedInterval.nearCenter_rep
