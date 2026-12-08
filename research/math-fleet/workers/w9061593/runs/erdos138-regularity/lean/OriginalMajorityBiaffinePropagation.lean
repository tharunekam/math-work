import Mathlib.Tactic

namespace E138Regularity.Higher.Majority

def line {K : Type*} [Field K] (coeff : K × K) (x : K) : K :=
  coeff.1+x*coeff.2

/-- Two evaluations determine the actual field-affine coefficients. -/
theorem line_eq_of_two {K : Type*} [Field K] (r s : K×K) {x y : K}
    (distinct : x≠y) (first : line r x=line s x) (second : line r y=line s y) : r=s := by
  rcases r with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  change a+x*b=c+x*d at first
  change a+y*b=c+y*d at second
  have product : (x-y)*(b-d)=0 := by linear_combination first-second
  have slopes : b=d := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr distinct))
  subst d
  have intercepts : a=c := add_right_cancel first
  rw [intercepts]

/-- Exact synchronization on a genuine bipartite plane. The three gridded
incidence hypotheses say which double witnesses the two majority counting
steps supply. The conclusion uses the actual physical coordinates, including
all lower-degree parts of the polynomial. -/
theorem physical_biaffine_of_two_point_propagation
    {X Y K : Type*} [Field K] (cx : X→K) (cy : Y→K) (marked : X→Y→Prop)
    (row : X→K×K) (col : Y→K×K)
    (consistent : ∀ x y, marked x y → line (row x) (cy y)=line (col y) (cx x))
    (x₀ x₁ : X) (distinct : cx x₀≠cx x₁) (A : Y→Prop) (G : X→Prop)
    (seed : ∀ y, A y → marked x₀ y ∧ marked x₁ y)
    (grow : ∀ x, G x → ∃ u v, cy u≠cy v ∧ A u ∧ A v ∧ marked x u ∧ marked x v)
    (close : ∀ y, (∃ x, marked x y) →
      ∃ u v, cx u≠cx v ∧ G u ∧ G v ∧ marked u y ∧ marked v y) :
    ∃ a b c d : K, ∀ x y, marked x y →
      line (row x) (cy y)=a+b*cx x+c*cy y+d*cx x*cy y := by
  let slope₀ := ((row x₁).1-(row x₀).1)/(cx x₁-cx x₀)
  let slope₁ := ((row x₁).2-(row x₀).2)/(cx x₁-cx x₀)
  let R (x : X) : K×K :=
    ((row x₀).1+(cx x-cx x₀)*slope₀, (row x₀).2+(cx x-cx x₀)*slope₁)
  let C (y : Y) : K×K :=
    (line (row x₀) (cy y)-cx x₀*(slope₀+cy y*slope₁), slope₀+cy y*slope₁)
  have cross (x : X) (y : Y) : line (R x) (cy y)=line (C y) (cx x) := by
    dsimp [R,C,line]
    ring
  have at₀ : R x₀=row x₀ := by
    apply Prod.ext <;> simp [R]
  have denominator : cx x₁-cx x₀≠0 := sub_ne_zero.mpr distinct.symm
  have at₁ : R x₁=row x₁ := by
    apply Prod.ext <;> dsimp [R,slope₀,slope₁] <;> field_simp [denominator] <;> ring
  have seeded {y : Y} (hy : A y) : col y=C y := by
    obtain ⟨h₀,h₁⟩ := seed y hy
    apply line_eq_of_two _ _ distinct
    · exact (consistent x₀ y h₀).symm.trans (at₀ ▸ cross x₀ y)
    · exact (consistent x₁ y h₁).symm.trans (at₁ ▸ cross x₁ y)
  have growing {x : X} (hx : G x) : row x=R x := by
    obtain ⟨u,v,ne,au,av,hu,hv⟩ := grow x hx
    apply line_eq_of_two _ _ ne
    · rw [consistent x u hu, seeded au, cross]
    · rw [consistent x v hv, seeded av, cross]
  have closed {y : Y} (hy : ∃ x, marked x y) : col y=C y := by
    obtain ⟨u,v,ne,gu,gv,hu,hv⟩ := close y hy
    apply line_eq_of_two _ _ ne
    · rw [←consistent u y hu, growing gu, cross]
    · rw [←consistent v y hv, growing gv, cross]
  refine ⟨(row x₀).1-cx x₀*slope₀,slope₀,(row x₀).2-cx x₀*slope₁,slope₁,?_⟩
  intro x y h
  rw [consistent x y h, closed ⟨x,h⟩, ←cross x y]
  dsimp [R,line]
  ring

end E138Regularity.Higher.Majority
