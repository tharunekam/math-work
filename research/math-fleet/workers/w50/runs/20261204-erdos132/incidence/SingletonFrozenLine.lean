import SingletonActualAnchors

namespace Erdos132.SingletonDistanceField
open Erdos132.CircleCubes (dSq)
open scoped Classical

def interpolate (p q : XY) (t : ℝ) : XY :=
  ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)

theorem interpolate_square (p q x : XY) (t : ℝ) :
    dSq x (interpolate p q t) =
      (1-t)*dSq x p+t*dSq x q-t*(1-t)*dSq p q := by
  simp only [interpolate,dSq]
  ring

private theorem recover_one (F : Subfield ℝ) {a b c x y z k : ℝ}
    (ha : a∈F) (hb : b∈F) (hc : c∈F) (hk : k∈F)
    (hy : y∈F) (hz : z∈F) (hn : a≠0)
    (eq : a*x+b*y+c*z=k) : x∈F := by
  have val : x=(k-b*y-c*z)/a := by
    apply (eq_div_iff hn).mpr
    nlinarith only [eq]
  rw [val]
  exact F.div_mem (F.sub_mem (F.sub_mem hk (F.mul_mem hb hy)) (F.mul_mem hc hz)) ha

/-- All three radii are frozen if a nonzero frozen combination of their values
uses three nonzero coefficients with sum zero, and d is the only exceptional value. -/
theorem three_radii (F : Subfield ℝ) {a b c x y z k d : ℝ}
    (ha : a∈F) (hb : b∈F) (hc : c∈F) (hk : k∈F) (foreign : d∉F)
    (na : a≠0) (nb : b≠0) (nc : c≠0) (nk : k≠0)
    (sum : a+b+c=0) (eq : a*x+b*y+c*z=k)
    (px : x=d ∨ x∈F) (py : y=d ∨ y∈F) (pz : z=d ∨ z∈F) :
    x∈F ∧ y∈F ∧ z∈F := by
  have two {s w v : ℝ} (hs : s∈F) (hw : w∈F) (hn : s≠0) (hv : v∈F)
      (he : s*d+w*v=k) : False := by
    apply foreign
    have val : d=(k-w*v)/s := by
      apply (eq_div_iff hn).mpr
      nlinarith only [he]
    rw [val]
    exact F.div_mem (F.sub_mem hk (F.mul_mem hw hv)) hs
  rcases px with hx|hx <;> rcases py with hy|hy <;> rcases pz with hz|hz
  · rw [hx,hy,hz] at eq
    exfalso
    apply nk
    calc
      k = (a+b+c)*d := by linear_combination -eq
      _ = 0 := by rw [sum,zero_mul]
  · rw [hx,hy] at eq
    exact False.elim (two (F.neg_mem hc) hc (neg_ne_zero.mpr nc) hz (by
      linear_combination eq - d*sum))
  · rw [hx,hz] at eq
    exact False.elim (two (F.neg_mem hb) hb (neg_ne_zero.mpr nb) hy (by
      linear_combination eq - d*sum))
  · exact ⟨recover_one F ha hb hc hk hy hz na eq,hy,hz⟩
  · rw [hy,hz] at eq
    exact False.elim (two (F.neg_mem ha) ha (neg_ne_zero.mpr na) hx (by
      linear_combination eq - d*sum))
  · exact ⟨hx,recover_one F hb ha hc hk hx hz nb (by linear_combination eq),hz⟩
  · exact ⟨hx,hy,recover_one F hc ha hb hk hx hy nc (by linear_combination eq)⟩
  · exact ⟨hx,hy,hz⟩

/-- A frozen collinear triple consists entirely of globally frozen anchors.
No cardinality threshold or generic-position assumption is needed. -/
theorem frozen_line_isolates (F : Subfield ℝ) {p q x : XY} {t d : ℝ}
    (distinct : p≠q) (t0 : t≠0) (t1 : t≠1) (foreign : d∉F)
    (pq : dSq p q∈F) (pc : dSq p (interpolate p q t)∈F)
    (qc : dSq q (interpolate p q t)∈F)
    (px : dSq x p=d ∨ dSq x p∈F) (qx : dSq x q=d ∨ dSq x q∈F)
    (cx : dSq x (interpolate p q t)=d ∨ dSq x (interpolate p q t)∈F) :
    dSq x p∈F ∧ dSq x q∈F ∧ dSq x (interpolate p q t)∈F := by
  have nz := CircleCubes.dSq_ne_zero distinct
  have coord : 2*dSq p q*t=dSq p (interpolate p q t)-dSq q (interpolate p q t)+dSq p q := by
    simp only [interpolate,dSq]
    ring
  have ht : t∈F := by
    have val : t=(dSq p (interpolate p q t)-dSq q (interpolate p q t)+dSq p q)/(2*dSq p q) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) nz)).mpr
      nlinarith only [coord]
    rw [val]
    exact F.div_mem (F.add_mem (F.sub_mem pc qc) pq) (F.mul_mem (F.natCast_mem 2) pq)
  have ht' := F.sub_mem F.one_mem ht
  have nt : 1-t≠0 := by intro h; apply t1; linarith
  apply three_radii F ht' ht (F.neg_mem F.one_mem) (F.mul_mem (F.mul_mem ht ht') pq)
    foreign nt t0 (by norm_num) (mul_ne_zero (mul_ne_zero t0 nt) nz) (by ring) _ px qx cx
  linear_combination -interpolate_square p q x t

end Erdos132.SingletonDistanceField

#print axioms Erdos132.SingletonDistanceField.interpolate_square
#print axioms Erdos132.SingletonDistanceField.three_radii
#print axioms Erdos132.SingletonDistanceField.frozen_line_isolates
