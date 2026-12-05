module
prelude
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos41.MomentCurveShift

variable {K : Type*} [Field K]

def residual (a b c : K) : K := (b/a)^2 + a^2/3 - 4*c/(3*a)

def RowAt (a b c s : K) : Prop :=
  ∃ u v w z : K, u+v=s ∧ w+z=s-a ∧ u^2+v^2-w^2-z^2=b ∧
    u^3+v^3-w^3-z^3=c

/-- The two unordered pairs at the specified first moment exist exactly
when both of their ordinary discriminants are squares in the field. -/
theorem rowAt_iff_two_squares (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    {a b c s : K} (ha : a≠0) :
    RowAt a b c s ↔
      (∃ d : K, d^2 = (s-b/a-a)^2 - residual a b c) ∧
      (∃ e : K, e^2 = (s-b/a)^2 - residual a b c) := by
  constructor
  · rintro ⟨u,v,w,z,hu,hw,hb,hc⟩
    have aeq : a=u+v-w-z := by rw [← hu] at hw; calc
      a = (u+v)-(w+z) := by rw [hw]; ring
      _ = _ := by ring
    subst s
    subst a
    subst b
    subst c
    refine ⟨⟨u-v,?_⟩,⟨w-z,?_⟩⟩ <;> unfold residual <;> field_simp [ha,h3] <;> ring
  · rintro ⟨⟨d,hd⟩,⟨e,he⟩⟩
    refine ⟨(s+d)/2,(s-d)/2,(s-a+e)/2,(s-a-e)/2,?_,?_,?_,?_⟩
    · field_simp [h2]; ring
    · field_simp [h2]; ring
    · have squares (x y : K) : ((x+y)/2)^2+((x-y)/2)^2=(x^2+y^2)/2 := by
        field_simp [h2]; ring
      rw [show ((s+d)/2)^2+((s-d)/2)^2-((s-a+e)/2)^2-((s-a-e)/2)^2 =
        (((s+d)/2)^2+((s-d)/2)^2)-(((s-a+e)/2)^2+((s-a-e)/2)^2) by ring,
        squares, squares, hd, he]
      unfold residual
      field_simp [h2,h3,ha]
      ring
    · have cubes (x y : K) : ((x+y)/2)^3+((x-y)/2)^3=(x^3+3*x*y^2)/(2*2) := by
        field_simp [h2]; ring
      rw [show ((s+d)/2)^3+((s-d)/2)^3-((s-a+e)/2)^3-((s-a-e)/2)^3 =
        (((s+d)/2)^3+((s-d)/2)^3)-(((s-a+e)/2)^3+((s-a-e)/2)^3) by ring,
        cubes, cubes, hd, he]
      unfold residual
      field_simp [h2,h3,ha]
      ring

/-- Vanishing of the common quadratic residual is exactly the true
difference locus. The two field parameters can be read off from a and b. -/
theorem residual_zero_iff_difference (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    {a b c : K} (ha : a≠0) :
    residual a b c=0 ↔ ∃ i j : K, i-j=a ∧ i^2-j^2=b ∧ i^3-j^3=c := by
  constructor
  · intro h
    refine ⟨(b/a+a)/2,(b/a-a)/2,?_,?_,?_⟩
    · field_simp [h2,ha]; ring
    · field_simp [h2,ha]; ring
    · have h4 : (4:K) ≠ 0 := by
        rw [show (4:K)=2*2 by ring]
        exact mul_ne_zero h2 h2
      have eq : (4*c)/(3*a)=(b/a)^2+a^2/3 := (sub_eq_zero.mp h).symm
      have hc := (div_eq_iff (mul_ne_zero h3 ha)).mp eq
      have solve : c=((b/a)^2+a^2/3)*(3*a)/4 := (eq_div_iff h4).mpr (by
        calc
          c*4 = 4*c := by ring
          _ = _ := hc)
      rw [solve]
      field_simp [h2,h3,h4,ha]; ring
  · rintro ⟨i,j,rfl,rfl,rfl⟩
    unfold residual
    field_simp [h3,ha]
    ring

end Erdos41.MomentCurveShift
#print axioms Erdos41.MomentCurveShift.rowAt_iff_two_squares
#print axioms Erdos41.MomentCurveShift.residual_zero_iff_difference
