import Mathlib

namespace Erdos132.ShapeField

abbrev Site := ℝ × ℝ

def rationalOver (K : Subfield ℝ) (p : Site) : Prop := p.1∈K ∧ p.2∈K

def squareClosed (K : Subfield ℝ) : Prop := ∀x : ℝ, x^2∈K → x∈K

def lengthSq (p q : Site) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

/-- The intersection of a known line and a known circle is defined over a
square-root-closed real field. The radius itself may be given by its square. -/
theorem line_circle {K : Subfield ℝ} (closed : squareClosed K)
    {a b c u v s x y : ℝ}
    (ha : a∈K) (hb : b∈K) (hc : c∈K) (hu : u∈K) (hv : v∈K) (hs : s∈K)
    (direction : a≠0 ∨ b≠0) (line : a*x+b*y=c)
    (circle : (x-u)^2+(y-v)^2=s) : x∈K ∧ y∈K := by
  let h := c-a*u-b*v
  let w := -b*(x-u)+a*(y-v)
  let L := a^2+b^2
  have hK : h∈K := K.sub_mem (K.sub_mem hc (K.mul_mem ha hu)) (K.mul_mem hb hv)
  have LK : L∈K := K.add_mem (K.pow_mem ha 2) (K.pow_mem hb 2)
  have L0 : L≠0 := by
    dsimp [L]
    rcases direction with d | d
    · nlinarith [sq_pos_of_ne_zero d,sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero d,sq_nonneg a]
  have heq : h=a*(x-u)+b*(y-v) := by dsimp [h]; linarith
  have weq : w^2=L*s-h^2 := by rw [heq,←circle]; dsimp [w,L]; ring
  have wK : w∈K := by
    apply closed w
    rw [weq]
    exact K.sub_mem (K.mul_mem LK hs) (K.pow_mem hK 2)
  have xeq : x-u=(a*h-b*w)/L := by
    apply (eq_div_iff_mul_eq L0).mpr
    rw [heq]
    dsimp [L,w]
    ring
  have yeq : y-v=(b*h+a*w)/L := by
    apply (eq_div_iff_mul_eq L0).mpr
    rw [heq]
    dsimp [L,w]
    ring
  have xK : x-u∈K := by
    rw [xeq]
    exact K.div_mem (K.sub_mem (K.mul_mem ha hK) (K.mul_mem hb wK)) LK
  have yK : y-v∈K := by
    rw [yeq]
    exact K.div_mem (K.add_mem (K.mul_mem hb hK) (K.mul_mem ha wK)) LK
  constructor
  · simpa only [sub_add_cancel] using K.add_mem xK hu
  · simpa only [sub_add_cancel] using K.add_mem yK hv

/-- A known squared distance together with a known difference of two other
squared distances already forces the observer into the old field. -/
theorem spoke_and_difference {K : Subfield ℝ} (closed : squareClosed K)
    {x p q r : Site} (hp : rationalOver K p) (hq : rationalOver K q) (hr : rationalOver K r)
    (apart : q≠r) (known : lengthSq x p∈K) (gap : lengthSq x q-lengthSq x r∈K) :
    rationalOver K x := by
  let a := 2*(r.1-q.1)
  let b := 2*(r.2-q.2)
  let c := (lengthSq x q-lengthSq x r) - (q.1^2+q.2^2) + (r.1^2+r.2^2)
  have twoK : (2:ℝ)∈K := by exact_mod_cast K.natCast_mem 2
  have ha : a∈K := K.mul_mem twoK (K.sub_mem hr.1 hq.1)
  have hb : b∈K := K.mul_mem twoK (K.sub_mem hr.2 hq.2)
  have hc : c∈K := K.add_mem (K.sub_mem gap (K.add_mem (K.pow_mem hq.1 2) (K.pow_mem hq.2 2)))
    (K.add_mem (K.pow_mem hr.1 2) (K.pow_mem hr.2 2))
  have nonzero : a≠0 ∨ b≠0 := by
    by_contra! e
    rcases e with ⟨e,f⟩
    apply apart
    apply Prod.ext
    · dsimp [a] at e; linarith
    · dsimp [b] at f; linarith
  have line : a*x.1+b*x.2=c := by dsimp [a,b,c,lengthSq]; ring
  exact line_circle closed ha hb hc hp.1 hp.2 known nonzero line rfl

theorem no_two_old {K : Subfield ℝ} (closed : squareClosed K)
    {x p q : Site} (outside : ¬rationalOver K x) (hp : rationalOver K p)
    (hq : rationalOver K q) (apart : p≠q) (first : lengthSq x p∈K) :
    lengthSq x q∉K := by
  intro second
  exact outside (spoke_and_difference closed hp hp hq apart first (K.sub_mem first second))

theorem no_equal_spokes_of_old {K : Subfield ℝ} (closed : squareClosed K)
    {x p q r : Site} (outside : ¬rationalOver K x) (hp : rationalOver K p)
    (hq : rationalOver K q) (hr : rationalOver K r) (apart : q≠r)
    (first : lengthSq x p∈K) : lengthSq x q≠lengthSq x r := by
  intro eq
  apply outside
  apply spoke_and_difference closed hp hq hr apart first
  rw [eq,sub_self]
  exact K.zero_mem

#print axioms line_circle
#print axioms spoke_and_difference
#print axioms no_two_old
#print axioms no_equal_spokes_of_old

end Erdos132.ShapeField
