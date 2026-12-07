import HeronFrameTransport
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Erdos132.AnchorScaleSeparation
open Erdos132.HeronFrameAlgebra Erdos132.HeronFrameTransport

/-- An affine real coordinate as the scale parameter varies. -/
def Affine (f : ℝ → ℝ) : Prop := ∃ a b : ℝ, ∀ t, f t = a + b*t

private theorem const (c : ℝ) : Affine (fun _ => c) :=
  ⟨c,0,fun _ => by ring⟩

private theorem add {f g : ℝ → ℝ} (hf : Affine f) (hg : Affine g) :
    Affine (fun t => f t+g t) := by
  obtain ⟨a,b,F⟩ := hf
  obtain ⟨c,d,G⟩ := hg
  exact ⟨a+c,b+d,fun t => by rw [F,G]; ring⟩

private theorem sub {f g : ℝ → ℝ} (hf : Affine f) (hg : Affine g) :
    Affine (fun t => f t-g t) := by
  obtain ⟨a,b,F⟩ := hf
  obtain ⟨c,d,G⟩ := hg
  exact ⟨a-c,b-d,fun t => by rw [F,G]; ring⟩

private theorem scale (k : ℝ) {f : ℝ → ℝ} (hf : Affine f) :
    Affine (fun t => k*f t) := by
  obtain ⟨a,b,F⟩ := hf
  exact ⟨k*a,k*b,fun t => by rw [F]; ring⟩

/-- A positive definite norm of an affine displacement can agree with a
nonzero linear squared length at at most two distinct parameters. -/
theorem norm_roots (h w a b c d : ℝ) (hp : 0<h) (wp : w≠0) (x y : ℝ) (ne : x≠y)
    (hx : h*(a+b*x)^2+(c+d*x)^2=w*x)
    (hy : h*(a+b*y)^2+(c+d*y)^2=w*y) {z : ℝ}
    (hz : h*(a+b*z)^2+(c+d*z)^2=w*z) : z=x ∨ z=y := by
  by_cases zx : z=x
  · exact Or.inl zx
  by_cases zy : z=y
  · exact Or.inr zy
  let lead := h*b^2+d^2
  let lin := 2*h*a*b+2*c*d-w
  have diff (i j : ℝ) (ij : i≠j) (hi : h*(a+b*i)^2+(c+d*i)^2=w*i)
      (hj : h*(a+b*j)^2+(c+d*j)^2=w*j) : lead*(i+j)+lin=0 := by
    exact (mul_eq_zero.mp (show (i-j)*(lead*(i+j)+lin)=0 by
      dsimp only [lead,lin]
      linear_combination hi-hj)).resolve_left (sub_ne_zero.mpr ij)
  have xy := diff x y ne hx hy
  have xz := diff x z zx.symm hx hz
  have van : lead=0 := (mul_eq_zero.mp (show (y-z)*lead=0 by
    linear_combination xy-xz)).resolve_left (sub_ne_zero.mpr zy.symm)
  have b0 : b=0 := by
    by_contra nb
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hp (sq_pos_of_ne_zero nb))
      (sq_nonneg d))) van
  have d0 : d=0 := by
    by_contra nd
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg b))
      (sq_pos_of_ne_zero nd))) van
  have hl : -w=0 := by simpa [lead,lin,b0,d0] using xy
  exact (wp (neg_eq_zero.mp hl)).elim

/-- All distances to the three anchors enter affinely. The anchor triangle
stays fixed, and its positive Heron determinant gives at most two possible
scales for an edge that varies proportionally to the parameter. -/
theorem frame_roots {ι : Type*} (s : ℝ → ι → ι → ℝ)
    (affine : ∀i j,Affine (fun t => s t i j)) (o b c i j : ι)
    (d e f w : ℝ) (dpos : 0<d) (hpos : 0<heron d e f) (wpos : 0<w)
    (ab : ∀t,s t o b=d) (ac : ∀t,s t o c=e) (bc : ∀t,s t b c=f)
    (varies : ∀t,s t i j=t*w) (x y : ℝ) (ne : x≠y)
    (hx : Equation (s x) o b c i j) (hy : Equation (s y) o b c i j)
    {z : ℝ} (hz : Equation (s z) o b c i j) : z=x ∨ z=y := by
  let X (v : ι) (t : ℝ) := along d (s t o v) (s t b v)
  let Y (v : ι) (t : ℝ) := transverse d e (s t o v) (s t c v) (along d e f) (X v t)
  have xp (v : ι) : Affine (X v) := sub (add (const d) (affine o v)) (affine b v)
  have yp (v : ι) : Affine (Y v) :=
    sub (scale (2*d) (sub (add (const e) (affine o v)) (affine c v))) (scale (along d e f) (xp v))
  obtain ⟨p,q,dx⟩ := sub (xp i) (xp j)
  obtain ⟨r,k,dy⟩ := sub (yp i) (yp j)
  have row (t : ℝ) (good : Equation (s t) o b c i j) :
      heron d e f*(p+q*t)^2+(r+k*t)^2=(4*d*heron d e f*w)*t := by
    have exactRow : 4*d*heron d e f*(t*w)=
        heron d e f*(X i t-X j t)^2+(Y i t-Y j t)^2 := by
      simpa only [Equation,ab,ac,bc,varies,X,Y] using good
    rw [dx t,dy t] at exactRow
    linear_combination -exactRow
  exact norm_roots (heron d e f) (4*d*heron d e f*w) p q r k hpos
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) dpos.ne') hpos.ne') wpos.ne')
    x y ne (row x hx) (row y hy) (row z hz)

end Erdos132.AnchorScaleSeparation
#print axioms Erdos132.AnchorScaleSeparation.norm_roots
#print axioms Erdos132.AnchorScaleSeparation.frame_roots
