import FivePositiveRatio
import QuadraticPalettePlane

namespace Erdos132.FiveScaleInterval
open Erdos132.PlanarGram Erdos132.FivePositiveRatio Erdos132.QuadraticPalettePlane

private theorem table (r : ℝ) (h : 0≤4*r-(r-1)^2) (i j : Fin 5) :
    sqDist (site r i) (site r j)=(base i j:ℝ)+r*(coefficient i j:ℝ) := by
  have ok : 0≤r-(abscissa r)^2 := by unfold abscissa; nlinarith only [h]
  have length : (abscissa r)^2+(height r)^2=r := by
    unfold height
    rw [Real.sq_sqrt ok]
    ring
  have dot : 2*abscissa r=1-r := by unfold abscissa; ring
  rw [sqDist_coords]
  fin_cases i <;> fin_cases j
  · change ((0 : ℝ)-(0))^2+((0 : ℝ)-(0))^2=0+r*0
    nlinarith only [length,dot]
  · change ((0 : ℝ)-(-1))^2+((0 : ℝ)-(0))^2=1+r*0
    nlinarith only [length,dot]
  · change ((0 : ℝ)-(1))^2+((0 : ℝ)-(0))^2=1+r*0
    nlinarith only [length,dot]
  · change ((0 : ℝ)-(abscissa r))^2+((0 : ℝ)-(height r))^2=0+r*1
    nlinarith only [length,dot]
  · change ((0 : ℝ)-(-abscissa r))^2+((0 : ℝ)-(-height r))^2=0+r*1
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(0))^2+((0 : ℝ)-(0))^2=1+r*0
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(-1))^2+((0 : ℝ)-(0))^2=0+r*0
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(1))^2+((0 : ℝ)-(0))^2=4+r*0
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(abscissa r))^2+((0 : ℝ)-(height r))^2=2+r*0
    nlinarith only [length,dot]
  · change ((-1 : ℝ)-(-abscissa r))^2+((0 : ℝ)-(-height r))^2=0+r*2
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(0))^2+((0 : ℝ)-(0))^2=1+r*0
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(-1))^2+((0 : ℝ)-(0))^2=4+r*0
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(1))^2+((0 : ℝ)-(0))^2=0+r*0
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(abscissa r))^2+((0 : ℝ)-(height r))^2=0+r*2
    nlinarith only [length,dot]
  · change ((1 : ℝ)-(-abscissa r))^2+((0 : ℝ)-(-height r))^2=2+r*0
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(0))^2+((height r : ℝ)-(0))^2=0+r*1
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(-1))^2+((height r : ℝ)-(0))^2=2+r*0
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(1))^2+((height r : ℝ)-(0))^2=0+r*2
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(abscissa r))^2+((height r : ℝ)-(height r))^2=0+r*0
    nlinarith only [length,dot]
  · change ((abscissa r : ℝ)-(-abscissa r))^2+((height r : ℝ)-(-height r))^2=0+r*4
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(0))^2+((-height r : ℝ)-(0))^2=0+r*1
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(-1))^2+((-height r : ℝ)-(0))^2=0+r*2
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(1))^2+((-height r : ℝ)-(0))^2=2+r*0
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(abscissa r))^2+((-height r : ℝ)-(height r))^2=0+r*4
    nlinarith only [length,dot]
  · change ((-abscissa r : ℝ)-(-abscissa r))^2+((-height r : ℝ)-(-height r))^2=0+r*0
    nlinarith only [length,dot]

private theorem inj (r : ℝ) (h : 0≤4*r-(r-1)^2) : Function.Injective (site r) := by
  have pos : 0<r := by
    have nn : 0≤r := by nlinarith only [h,sq_nonneg (r-1)]
    apply lt_of_le_of_ne nn
    rintro rfl
    norm_num at h
  intro i j eq
  by_contra ne
  have graph : ∀a b : Fin 5,a≠b→0<base a b ∨ 0<coefficient a b := by decide
  have entry : 0<(base i j:ℝ)+r*(coefficient i j:ℝ) := by
    rcases graph i j ne with v|v
    · have vb : 0<(base i j:ℝ) := by exact_mod_cast v
      positivity
    · have vc : 0<(coefficient i j:ℝ) := by exact_mod_cast v
      positivity
  have zero := table r h i j
  rw [eq] at zero
  simp only [sqDist,dist_self,zero_pow (by decide : (2:ℕ)≠0)] at zero
  exact (ne_of_gt entry) zero.symm

/-- The exact set of parameters for the fixed five-site labelled tables.
The two endpoints also give five distinct sites, lying on a line. -/
theorem realized_iff (r : ℝ) :
    (∃P : Fin 5→Plane, Function.Injective P ∧
      ∀i j,sqDist (P i) (P j)=(base i j:ℝ)+r*(coefficient i j:ℝ)) ↔
    0≤4*r-(r-1)^2 := by
  constructor
  · rintro ⟨P,_,row⟩
    have d := row 0 1
    have e := row 0 3
    have f := row 1 3
    change sqDist (P 0) (P 1)=1+r*0 at d
    change sqDist (P 0) (P 3)=0+r*1 at e
    change sqDist (P 1) (P 3)=2+r*0 at f
    have heron := scaled_heron 1 (P 0) (P 1) (P 3)
    have nn : 0≤4*sqDist (P 0) (P 1)*sqDist (P 0) (P 3)-
        (sqDist (P 0) (P 1)+sqDist (P 0) (P 3)-sqDist (P 1) (P 3))^2 := by
      calc
        0 ≤ 4*(1*Erdos132.QuadraticPaletteAlgebra.area (coords (P 0)) (coords (P 1)) (coords (P 3)))^2 := by positivity
        _ = _ := by simpa only [lengthSq,one_mul] using heron.symm
    rw [d,e,f] at nn
    nlinarith only [nn]
  · intro h
    exact ⟨site r,inj r h,table r h⟩

theorem exact_interval (r : ℝ) :
    (∃P : Fin 5→Plane, Function.Injective P ∧
      ∀i j,sqDist (P i) (P j)=(base i j:ℝ)+r*(coefficient i j:ℝ)) ↔
      3-Real.sqrt 8≤r ∧ r≤3+Real.sqrt 8 := by
  rw [realized_iff]
  have sq : 0≤4*r-(r-1)^2 ↔ (r-3)^2≤8 := by constructor <;> intro h <;> nlinarith only [h]
  have root : (Real.sqrt 8)^2=8 := Real.sq_sqrt (by norm_num)
  have abs : |r-3|≤Real.sqrt 8 ↔ (r-3)^2≤8 := by
    rw [←sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),sq_abs,root]
  rw [sq,←abs,abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

end Erdos132.FiveScaleInterval
#print axioms Erdos132.FiveScaleInterval.realized_iff
#print axioms Erdos132.FiveScaleInterval.exact_interval
