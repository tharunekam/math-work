import DiameterObserverEvenPolygon

noncomputable section
namespace Erdos132.DiameterObserverReflection
open Finset
open scoped Classical ComplexConjugate

/-- A nonconstant finite real palette preserved by an affine bijection has
slope plus or minus one. Its farthest pair gives both inequalities. -/
theorem affine_finite_slope (B : Finset ℝ) (many : 1<B.card) (s t : ℝ)
    (maps : ∀x∈B,s*x+t∈B) (onto : ∀y∈B,∃x∈B,s*x+t=y) : s=1 ∨ s= -1 := by
  classical
  have nonempty : B.Nonempty := card_pos.mp (by omega)
  let lo := B.min' nonempty
  let hi := B.max' nonempty
  have lm : lo∈B := min'_mem _ _
  have hm : hi∈B := max'_mem _ _
  have low (z : ℝ) (hz : z∈B) : lo≤z := min'_le _ _ hz
  have high (z : ℝ) (hz : z∈B) : z≤hi := le_max' _ _ hz
  have positive : 0<hi-lo := by
    by_contra! bad
    have all : B⊆{lo} := fun z hz=>mem_singleton.mpr (by linarith [low z hz,high z hz])
    have n := card_le_card all
    rw [card_singleton] at n
    omega
  have diameter {u v : ℝ} (um : u∈B) (vm : v∈B) : |u-v|≤hi-lo := by
    rw [abs_le]
    constructor <;> linarith [low u um,high u um,low v vm,high v vm]
  have image := diameter (maps hi hm) (maps lo lm)
  rw [show s*hi+t-(s*lo+t)=s*(hi-lo) by ring,abs_mul,abs_of_pos positive] at image
  obtain ⟨a,am,ah⟩ := onto hi hm
  obtain ⟨b,bm,bl⟩ := onto lo lm
  have pre := diameter am bm
  have scale : hi-lo=|s|*|a-b| := by
    rw [←abs_mul,show s*(a-b)=hi-lo by linear_combination ah-bl,abs_of_pos positive]
  have lower : hi-lo≤|s|*(hi-lo) := calc
    _ = |s|*|a-b| := scale
    _ ≤ _ := mul_le_mul_of_nonneg_left pre (abs_nonneg s)
  have one : |s|=1 := mul_right_cancel₀ positive.ne' ((le_antisymm image lower).trans (one_mul _).symm)
  rcases le_total 0 s with pos|neg
  · exact Or.inl (by simpa only [abs_of_nonneg pos] using one)
  · exact Or.inr (by rw [abs_of_nonpos neg] at one;linarith)

private theorem spoke_square_affine (w z : ℂ) (s : ℝ) (unit : ‖z‖=1) :
    dist z ((s:ℂ)*w)^2=s*dist z w^2+(s^2-s)*‖w‖^2+(1-s) := by
  have coords (u : ℂ) : ‖u‖^2=u.re^2+u.im^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
  have zz := coords z
  rw [unit,one_pow] at zz
  simp only [dist_eq_norm,coords,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  nlinarith only [zz,congrArg (fun q : ℝ=>s*q) zz]

/-- Two same-axis observers with identical nonconstant squared spoke sets
on a unit-circle footprint must be equal or opposite. -/
theorem same_axis_positions (T : Finset ℂ) (B : Finset ℝ) (broad : 1<B.card)
    (circle : ∀z∈T,‖z‖=1) (w v : ℂ) (wn : w≠0) (vn : v≠0)
    (phase : w/conj w=v/conj v)
    (left : T.image (fun z=>dist z w^2)=B) (right : T.image (fun z=>dist z v^2)=B) :
    v=w ∨ v= -w := by
  classical
  have wc : conj w≠0 := by intro e; apply wn; simpa using congrArg (fun z : ℂ=>conj z) e
  have vc : conj v≠0 := by intro e; apply vn; simpa using congrArg (fun z : ℂ=>conj z) e
  have line : conj (v/w)=v/w := by
    rw [map_div₀]
    field_simp [wc,wn,vc] at phase ⊢
    linear_combination phase
  let s := (v/w).re
  have embedded : (s:ℂ)=v/w := by
    apply Complex.ext
    · rfl
    · have e := congrArg Complex.im line
      simp only [Complex.conj_im] at e
      rw [Complex.ofReal_im]
      linarith
  have vw : v=(s:ℂ)*w := by rw [embedded,div_mul_cancel₀ _ wn]
  let t := (s^2-s)*‖w‖^2+(1-s)
  have law (z : ℂ) (hz : z∈T) : dist z v^2=s*dist z w^2+t := by
    rw [vw,spoke_square_affine w z s (circle z hz)]
    dsimp only [t];ring
  have maps (x : ℝ) (hx : x∈B) : s*x+t∈B := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (left.symm ▸ hx)
    rw [←eq,←law z hz,←right]
    exact mem_image_of_mem _ hz
  have onto (y : ℝ) (hy : y∈B) : ∃x∈B,s*x+t=y := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (right.symm ▸ hy)
    exact ⟨_,left ▸ mem_image_of_mem _ hz,(law z hz).symm.trans eq⟩
  rcases affine_finite_slope B broad s t maps onto with plus|minus
  · exact Or.inl (by rw [vw,plus];simp)
  · exact Or.inr (by rw [vw,minus];simp)

end Erdos132.DiameterObserverReflection
#print axioms Erdos132.DiameterObserverReflection.affine_finite_slope
#print axioms Erdos132.DiameterObserverReflection.same_axis_positions
