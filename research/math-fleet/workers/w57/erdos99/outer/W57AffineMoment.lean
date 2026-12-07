import OMAReductions.R_Erdos99_erdos_99_R2
import Mathlib.Analysis.LocallyConvex.Separation

open Set Metric EuclideanGeometry
open scoped Classical ComplexConjugate

namespace W57.AffineMoment

/-- The doubled-argument point on the unit circle of a nonzero displacement. -/
noncomputable def moment (z : ℂ) : ℂ :=
  ⟨(z.re^2-z.im^2)/Complex.normSq z, 2*z.re*z.im/Complex.normSq z⟩

noncomputable def momentsAt (A : Finset ℝ²) (r : ℝ) : Finset ℂ :=
  ((A ×ˢ A).filter (fun e : ℝ² × ℝ² => dist e.1 e.2 = r)).image
    (fun e => moment (Complex.orthonormalBasisOneI.repr.symm (e.1-e.2)))

private theorem moment_mem {A : Finset ℝ²} {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A)
    {r : ℝ} (h : dist p q = r) :
    moment (Complex.orthonormalBasisOneI.repr.symm (p-q)) ∈ momentsAt A r :=
  Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,h⟩,rfl⟩

private theorem dual_coordinates (f : StrongDual ℝ ℂ) (z : ℂ) :
    f z = z.re*f 1+z.im*f Complex.I := by
  have he : z.re • (1:ℂ)+z.im • Complex.I=z := by
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
  calc
    f z = f (z.re • (1:ℂ)+z.im • Complex.I) := congrArg f he.symm
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

private noncomputable def velocity (f : StrongDual ℝ ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  ⟨(f 1-r)*z.re+f Complex.I*z.im, f Complex.I*z.re+(-f 1-r)*z.im⟩

private theorem velocity_sub (f : StrongDual ℝ ℂ) (r : ℝ) (z w : ℂ) :
    velocity f r (z-w) = velocity f r z-velocity f r w := by
  apply Complex.ext <;> simp only [velocity,Complex.sub_re,Complex.sub_im] <;> ring

/-- First variation of the squared length, divided by two, in the trace-free
linear deformation adjusted by an isotropic shift. -/
private theorem directional_variation {z : ℂ} (hn : z ≠ 0) (f : StrongDual ℝ ℂ) (r : ℝ) :
    inner ℝ z (velocity f r z) = Complex.normSq z*(f (moment z)-r) := by
  have hh : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hn).ne'
  rw [Complex.inner,dual_coordinates f (moment z)]
  simp only [moment,velocity,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  field_simp [hh]
  rw [Complex.normSq_apply]
  ring

/-- Every unrestricted optimal placement passes the two-dimensional affine test:
the convex hull of its doubled unit directions meets that of its diameter directions. -/
theorem moment_hulls_meet {A : Finset ℝ²} (ha : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    (convexHull ℝ (momentsAt A 1 : Set ℂ) ∩
      convexHull ℝ (momentsAt A (diam (A : Set ℝ²)) : Set ℂ)).Nonempty := by
  classical
  let D := diam (A : Set ℝ²)
  let T := momentsAt A D
  let U := momentsAt A 1
  let e := Complex.orthonormalBasisOneI.repr
  by_contra hn
  have hdis : Disjoint (convexHull ℝ (T : Set ℂ)) (convexHull ℝ (U : Set ℂ)) :=
    Set.disjoint_left.mpr (fun z ht hu => hn ⟨z,hu,ht⟩)
  obtain ⟨f,r,s,hT,hrs,hU⟩ :=
    geometric_hahn_banach_compact_closed (convex_convexHull ℝ (T : Set ℂ))
      (T.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ (U : Set ℂ))
      (U.finite_toSet.isCompact_convexHull ℝ).isClosed hdis
  let v (p : ℝ²) := e (velocity f r (e.symm p))
  let z (p q : ℝ²) := e.symm (p-q)
  have nz {p q : ℝ²} (hne : p ≠ q) : z p q ≠ 0 := by
    intro he
    apply hne
    apply sub_eq_zero.mp
    apply e.symm.injective
    simpa only [map_zero] using he
  have work (p q : ℝ²) (hpq : p ≠ q) :
      inner ℝ (p-q) (v p-v q) = Complex.normSq (z p q)*(f (moment (z p q))-r) := by
    have hv : e.symm (v p-v q) = velocity f r (z p q) := by
      simp only [v,z,map_sub,LinearIsometryEquiv.symm_apply_apply,velocity_sub]
    rw [← LinearIsometryEquiv.inner_map_map e.symm (p-q) (v p-v q),hv]
    exact directional_variation (nz hpq) f r
  have unitWork (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (he : dist p q=1) :
      0 ≤ inner ℝ (p-q) (v p-v q) := by
    have hne : p ≠ q := by rintro rfl; simp at he
    rw [work p q hne]
    have him : moment (z p q) ∈ convexHull ℝ (U : Set ℂ) :=
      subset_convexHull ℝ _ (moment_mem hp hq he)
    exact mul_nonneg (Complex.normSq_nonneg _) (sub_nonneg.mpr (hrs.trans (hU _ him)).le)
  obtain ⟨p,hp,q,hq,hd,hw⟩ :=
    OMA.R_Erdos99_erdos_99_R2.no_contracting_velocity ha hmin v unitWork
  obtain ⟨x,hx,y,hy,hxy⟩ := ha.2
  have hpos : 0 < D := by
    have hle := dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
    change 0 < diam (A : Set ℝ²)
    linarith only [hle,hxy]
  have hne : p ≠ q := by
    rintro rfl
    rw [dist_self] at hd
    exact hpos.ne' hd.symm
  have him : moment (z p q) ∈ convexHull ℝ (T : Set ℂ) :=
    subset_convexHull ℝ _ (moment_mem hp hq hd)
  exact (not_lt_of_ge hw) ((work p q hne).trans_lt
    (mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr (nz hne)) (sub_neg.mpr (hT _ him))))

#print axioms moment_hulls_meet

end W57.AffineMoment
