import PlanarGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Card

namespace Erdos132.ReflectionApollonius
open Finset Erdos132.PlanarGram
open scoped Classical

private def circle (U V C : ℝ) (z : ℝ × ℝ) : Prop :=
  z.1^2+z.2^2=U*z.1+V*z.2+C
private def line (A B T : ℝ) (z : ℝ × ℝ) : Prop := A*z.1+B*z.2=T

private theorem roots {A B C x y z : ℝ} (ha : A≠0) (xy : x≠y)
    (hx : A*x^2+B*x+C=0) (hy : A*y^2+B*y+C=0) (hz : A*z^2+B*z+C=0) :
    z=x ∨ z=y := by
  by_cases same : z=x
  · exact Or.inl same
  · right
    have left : (x-y)*(A*(x+y)+B)=0 := by linear_combination hx-hy
    have other : (z-x)*(A*(z+x)+B)=0 := by linear_combination hz-hx
    have l := (mul_eq_zero.mp left).resolve_left (sub_ne_zero.mpr xy)
    have o := (mul_eq_zero.mp other).resolve_left (sub_ne_zero.mpr same)
    have h : A*(z-y)=0 := by linear_combination o-l
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)

private theorem under_line {U V C A B T : ℝ} (bn : B≠0) {a b z : ℝ × ℝ}
    (ne : a≠b) (ca : circle U V C a) (cb : circle U V C b) (cz : circle U V C z)
    (la : line A B T a) (lb : line A B T b) (lz : line A B T z) :
    z=a ∨ z=b := by
  have unique {p q : ℝ × ℝ} (lp : line A B T p) (lq : line A B T q)
      (eq : p.1=q.1) : p=q := by
    apply Prod.ext eq
    have h : B*(p.2-q.2)=0 := by
      dsimp only [line] at lp lq
      rw [eq] at lp
      linear_combination lp-lq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left bn)
  have polynomial (p : ℝ × ℝ) (cp : circle U V C p) (lp : line A B T p) :
      (A^2+B^2)*p.1^2+(-2*T*A-U*B^2+V*B*A)*p.1+(T^2-V*B*T-C*B^2)=0 := by
    dsimp only [circle] at cp
    dsimp only [line] at lp
    linear_combination B^2*cp-(T-A*p.1+B*p.2-V*B)*lp
  have positive : 0<A^2+B^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero bn)
  rcases roots positive.ne' (fun eq => ne (unique la lb eq))
    (polynomial a ca la) (polynomial b cb lb) (polynomial z cz lz) with ea|eb
  · exact Or.inl (unique lz la ea)
  · exact Or.inr (unique lz lb eb)

private theorem on_two {U V C U' V' C' : ℝ} (different : U≠U' ∨ V≠V')
    {a b z : ℝ × ℝ} (ne : a≠b)
    (ca : circle U V C a) (cb : circle U V C b) (cz : circle U V C z)
    (da : circle U' V' C' a) (db : circle U' V' C' b) (dz : circle U' V' C' z) :
    z=a ∨ z=b := by
  have lin (x : ℝ × ℝ) (cx : circle U V C x) (dx : circle U' V' C' x) :
      line (U-U') (V-V') (C'-C) x := by
    dsimp only [circle] at cx dx
    dsimp only [line]
    linear_combination dx-cx
  by_cases same : V=V'
  · have un : U-U'≠0 := sub_ne_zero.mpr (different.resolve_right (not_ne_iff.mpr same))
    have cv (x : ℝ × ℝ) (cx : circle U V C x) : circle V U C x.swap := by
      dsimp only [circle,Prod.swap] at *
      linarith only [cx]
    have swap_line (x : ℝ × ℝ) (cx : circle U V C x) (dx : circle U' V' C' x) :
        line (V-V') (U-U') (C'-C) x.swap := by
      have h := lin x cx dx
      dsimp only [line,Prod.swap] at *
      linarith only [h]
    have nn : a.swap≠b.swap := fun he => ne (by simpa using congrArg Prod.swap he)
    rcases under_line un nn (cv a ca) (cv b cb) (cv z cz)
      (swap_line a ca da) (swap_line b cb db) (swap_line z cz dz) with eq|eq
    · exact Or.inl (by simpa using congrArg Prod.swap eq)
    · exact Or.inr (by simpa using congrArg Prod.swap eq)
  · exact under_line (sub_ne_zero.mpr same) ne ca cb cz (lin a ca da) (lin b cb db) (lin z cz dz)

private def xy (p : Plane) : ℝ × ℝ := (p 0,p 1)
private theorem injective_xy : Function.Injective xy := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- Two distinct off-axis centres scaled by the same real factor h have at
most two common opposite sites. The common factor k=h−1 must exclude zero
and −2, which follows for a genuine positive change of scale. -/
theorem opposite_card (S : Finset Plane) {p q : Plane} {k : ℝ} (k0 : k≠0)
    (km : k+2≠0) (pq : p≠q)
    (scaled_p : ∀ z∈S, k*sqDist p z=4*p 1*z 1)
    (scaled_q : ∀ z∈S, k*sqDist q z=4*q 1*z 1) : S.card≤2 := by
  classical
  by_cases small : S.card≤1
  · omega
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<S.card)
  let U := fun v : Plane => 2*v 0
  let V := fun v : Plane => 2*((k+2)/k)*v 1
  let C := fun v : Plane => -(v 0)^2-(v 1)^2
  have equation (v z : Plane) (h : k*sqDist v z=4*v 1*z 1) :
      circle (U v) (V v) (C v) (xy z) := by
    rw [sqDist_coords] at h
    dsimp only [U,V,C,xy,circle]
    field_simp [k0]
    linear_combination h
  have separate : U p≠U q ∨ V p≠V q := by
    by_contra! eq
    apply pq
    apply injective_xy
    apply Prod.ext
    · change p 0=q 0
      dsimp only [U] at eq
      linarith only [eq.1]
    · change p 1=q 1
      have fac : 2*((k+2)/k)≠0 := mul_ne_zero (by norm_num) (div_ne_zero km k0)
      exact mul_left_cancel₀ fac eq.2
  apply le_trans (Finset.card_le_card (t:={a,b}) ?_) Finset.card_le_two
  intro z hz
  have h := on_two separate (fun eq => ab (injective_xy eq))
    (equation p a (scaled_p a ha)) (equation p b (scaled_p b hb))
    (equation p z (scaled_p z hz)) (equation q a (scaled_q a ha))
    (equation q b (scaled_q b hb)) (equation q z (scaled_q z hz))
  rcases h with ea|eb
  · exact mem_insert.mpr (Or.inl (injective_xy ea))
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (injective_xy eb)))

end Erdos132.ReflectionApollonius
#print axioms Erdos132.ReflectionApollonius.opposite_card
