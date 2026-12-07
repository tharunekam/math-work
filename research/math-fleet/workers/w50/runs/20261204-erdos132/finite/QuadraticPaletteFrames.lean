import QuadraticPaletteField

namespace Erdos132.QuadraticPaletteFrames
open Erdos132.QuadraticPaletteAlgebra Erdos132.QuadraticPaletteField

variable {K : Subfield ℝ} {x : ℝ}

def value (x : ℝ) (s : K × K) : ℝ := (s.1:ℝ)+x*(s.2:ℝ)

/-- If the three anchor lengths are fixed and their triangle is nonflat,
none of the three spokes from a fourth site can carry a varying length. -/
theorem fixed_anchor_spokes (free : Independent K x)
    (d e f : K) (s t u : K × K) (hd : 0<(d:ℝ))
    (nonflat : 0<4*(d:ℝ)*(e:ℝ)-((d:ℝ)+(e:ℝ)-(f:ℝ))^2)
    (gram : determinant (d:ℝ) (e:ℝ) (f:ℝ) (value x s) (value x t) (value x u)=0) :
    (s.2:ℝ)=0 ∧ (t.2:ℝ)=0 ∧ (u.2:ℝ)=0 := by
  let g : K := d+e-f
  let h : K := 4*d*e-g^2
  let l₀ : K := d+s.1-t.1
  let l₁ : K := s.2-t.2
  let m₀ : K := 2*d*(e+s.1-u.1)-g*l₀
  let m₁ : K := 2*d*(s.2-u.2)-g*l₁
  have hh : 0<(h:ℝ) := by simpa [h,g] using nonflat
  have hl : (l₀:ℝ)+x*(l₁:ℝ)=(d:ℝ)+value x s-value x t := by
    simp only [l₀,l₁,value]; push_cast; ring
  have hm : (m₀:ℝ)+x*(m₁:ℝ)=2*(d:ℝ)*((e:ℝ)+value x s-value x u)-
      ((d:ℝ)+(e:ℝ)-(f:ℝ))*((d:ℝ)+value x s-value x t) := by
    simp only [m₀,m₁,l₀,l₁,g,value]; push_cast; ring
  have actual := gram_frame (d:ℝ) (e:ℝ) (f:ℝ) (value x s) (value x t) (value x u)
  dsimp only at actual
  rw [gram,mul_zero] at actual
  have row : 4*(d:ℝ)*(h:ℝ)*((s.1:ℝ)+x*(s.2:ℝ))=
      (h:ℝ)*((l₀:ℝ)+x*(l₁:ℝ))^2+((m₀:ℝ)+x*(m₁:ℝ))^2 := by
    rw [hl,hm]
    change 4*(d:ℝ)*(h:ℝ)*(value x s) = _
    simp only [h,g]
    push_cast
    linarith only [actual]
  obtain ⟨hs,hlz,hmz⟩ := frame_slopes free d h s.1 s.2 l₀ l₁ m₀ m₁ hd hh row
  have ht : (t.2:ℝ)=0 := by
    have v : (s.2:ℝ)-(t.2:ℝ)=0 := by simpa [l₁] using hlz
    linarith only [v,hs]
  have hu : (u.2:ℝ)=0 := by
    have z : 2*(d:ℝ)*((s.2:ℝ)-(u.2:ℝ))-(g:ℝ)*((s.2:ℝ)-(t.2:ℝ))=0 := by
      simpa [m₁,l₁] using hmz
    rw [hs,ht] at z
    have prod : (d:ℝ)*(u.2:ℝ)=0 := by nlinarith only [z]
    exact (mul_eq_zero.mp prod).resolve_left hd.ne'
  exact ⟨hs,ht,hu⟩

/-- The longest side of a flat triangle puts its middle weight strictly
between 0 and 1; every fourth site satisfies the metric variance identity. -/
theorem flat_variance (d e f s t u : ℝ) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (de : e≤d) (df : f≤d) (flat : 4*d*e-(d+e-f)^2=0)
    (gram : determinant d e f s t u=0) :
    let w := (d+e-f)/(2*d)
    0<w ∧ w<1 ∧ (1-w)*s+w*t-u=w*(1-w)*d := by
  let w := (d+e-f)/(2*d)
  change 0<w ∧ w<1 ∧ (1-w)*s+w*t-u=w*(1-w)*d
  have pos : 0<2*d := by positivity
  have ratio : 2*d*w=d+e-f := by
    dsimp only [w]
    field_simp [hd.ne']
  have low : 0<w := (div_pos (by linarith) pos)
  have high : w<1 := (div_lt_one pos).mpr (by linarith)
  have real : e=d*w^2 := by
    rw [← ratio] at flat
    have product : (4*d)*(e-d*w^2)=0 := by nlinarith only [flat]
    have ne : 4*d≠0 := (by positivity : 0<4*d).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left ne)
  have eq := gram_frame d e f s t u
  dsimp only at eq
  rw [flat,gram] at eq
  have linear : 2*d*(e+s-u)-(d+e-f)*(d+s-t)=0 := by nlinarith only [eq]
  have o := line_variance d e f s t u w ratio real linear
  have zero := (mul_eq_zero.mp o).resolve_left pos.ne'
  exact ⟨low,high,sub_eq_zero.mp zero⟩

end Erdos132.QuadraticPaletteFrames

#print axioms Erdos132.QuadraticPaletteFrames.fixed_anchor_spokes
#print axioms Erdos132.QuadraticPaletteFrames.flat_variance
