import Mathlib

namespace Erdos132.VerticalHyperbola

abbrev Site := ℝ × ℝ

def plus (p : Site) : ℝ := p.2 + p.1
def minus (p : Site) : ℝ := p.2 - p.1

def OnBranch (c : ℝ) (a p : Site) : Prop :=
  0 < plus p - plus a ∧ 0 < minus p - minus a ∧
    (plus p - plus a) * (minus p - minus a) = c

theorem light_injective {p q : Site} (h : plus p = plus q) (k : minus p = minus q) :
    p = q := by
  apply Prod.ext <;> dsimp [plus, minus] at h k <;> linarith

/-- The selected positive branch of a rectangular hyperbola has positive light coordinates. -/
theorem on_of_squared {c : ℝ} {a p : Site} (hc : 0 < c) (above : a.2 < p.2)
    (form : (p.2 - a.2)^2 - (p.1 - a.1)^2 = c) : OnBranch c a p := by
  have product : (plus p - plus a) * (minus p - minus a) = c := by
    dsimp [plus, minus]
    nlinarith [form]
  have positive : 0 < (plus p - plus a) * (minus p - minus a) := by rw [product]; exact hc
  rcases mul_pos_iff.mp positive with pos | neg
  · exact ⟨pos.1, pos.2, product⟩
  · dsimp [plus, minus] at neg
    linarith [neg.1, neg.2]

private theorem eliminate {c u v x y : ℝ}
    (h : x*y = c) (m : (x-u)*(y-v) = c) : v*x^2-u*v*x+u*c=0 := by
  have equation : x*v+u*y-u*v=0 := by nlinarith [h,m]
  calc
    v*x^2-u*v*x+u*c = x*(x*v+u*y-u*v) := by rw [←h]; ring
    _ = 0 := by rw [equation,mul_zero]

/-- Two distinct points on a positive hyperbola cannot remain on it after a
nontrivial translation. Only positivity of x and the shifted second x is needed. -/
theorem translate_unique {c u v x y X Y : ℝ} (hc : 0<c) (pos : 0<x) (shift : 0<X-u)
    (distinct : x≠X) (h : x*y=c) (k : X*Y=c)
    (hs : (x-u)*(y-v)=c) (ks : (X-u)*(Y-v)=c) : u=0 ∧ v=0 := by
  have first := eliminate h hs
  have second := eliminate k ks
  have factored : (x-X)*v*(x+X-u)=0 := by
    calc
      _ = (v*x^2-u*v*x+u*c)-(v*X^2-u*v*X+u*c) := by ring
      _ = 0 := by rw [first,second,sub_self]
  have last : x+X-u ≠ 0 := by linarith
  have inner := (mul_eq_zero.mp factored).resolve_right last
  have hv := (mul_eq_zero.mp inner).resolve_left (sub_ne_zero.mpr distinct)
  have hu : u*c=0 := by simpa [hv] using first
  exact ⟨(mul_eq_zero.mp hu).resolve_right (ne_of_gt hc),hv⟩

/-- Distinct pin translates have at most one common target, and two distinct
targets can belong to at most one pin translate. -/
theorem pseudolines {c : ℝ} {a b p q : Site} (hc : 0<c)
    (ap : OnBranch c a p) (aq : OnBranch c a q)
    (bp : OnBranch c b p) (bq : OnBranch c b q) : a=b ∨ p=q := by
  by_cases same : plus p-plus a=plus q-plus a
  · right
    apply light_injective
    · linarith
    · have diff : (plus p-plus a)*((minus p-minus a)-(minus q-minus a))=0 := by
        rw [mul_sub,ap.2.2,same,aq.2.2,sub_self]
      have m := (mul_eq_zero.mp diff).resolve_left (ne_of_gt ap.1)
      linarith
  · left
    let u := plus b-plus a
    let v := minus b-minus a
    have h₁ : (plus p-plus a-u)*(minus p-minus a-v)=c := by
      convert bp.2.2 using 1 <;> dsimp [u,v] <;> ring
    have h₂ : (plus q-plus a-u)*(minus q-minus a-v)=c := by
      convert bq.2.2 using 1 <;> dsimp [u,v] <;> ring
    have shifted : 0<plus q-plus a-u := by
      dsimp [u]
      linarith [bq.1]
    obtain ⟨hu,hv⟩ := translate_unique hc ap.1 shifted same ap.2.2 aq.2.2 h₁ h₂
    apply light_injective <;> dsimp [u,v] at hu hv <;> linarith

#print axioms on_of_squared
#print axioms translate_unique
#print axioms pseudolines

end Erdos132.VerticalHyperbola
