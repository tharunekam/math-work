import CircleFullSpokeOverlap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical

noncomputable def phase (z p : ℂ) : ℝ :=
  if z.arg-p.arg<0 then z.arg-p.arg+2*Real.pi else z.arg-p.arg

theorem phase_bounds (z p : ℂ) : 0≤phase z p ∧ phase z p≤2*Real.pi := by
  have zl := Complex.neg_pi_lt_arg z
  have pl := Complex.neg_pi_lt_arg p
  have zh := Complex.arg_le_pi z
  have ph := Complex.arg_le_pi p
  unfold phase
  split_ifs <;> constructor <;> linarith

private theorem phase_cos (z p : ℂ) : Real.cos (phase z p)=Real.cos (z.arg-p.arg) := by
  unfold phase
  split_ifs <;> simp
private theorem phase_sin (z p : ℂ) : Real.sin (phase z p)=Real.sin (z.arg-p.arg) := by
  unfold phase
  split_ifs <;> simp

private theorem phase_difference (z w p : ℂ) :
    Real.cos (phase z p-phase w p)=Real.cos (z.arg-w.arg) := by
  calc
    _=Real.cos ((z.arg-p.arg)-(w.arg-p.arg)) := by
      rw [Real.cos_sub,Real.cos_sub,phase_cos,phase_cos,phase_sin,phase_sin]
    _=_ := congrArg Real.cos (by ring)

private theorem norm_square (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem polar_square (z w : ℂ) :
    (dist z w)^2=‖z‖^2+‖w‖^2-2*‖z‖*‖w‖*Real.cos (z.arg-w.arg) := by
  calc
    _=(z.re-w.re)^2+(z.im-w.im)^2 := by rw [dist_eq_norm,norm_square,Complex.sub_re,Complex.sub_im]
    _=‖z‖^2+‖w‖^2-2*(z.re*w.re+z.im*w.im) := by nlinarith only [norm_square z,norm_square w]
    _=_ := by
      rw [Real.cos_sub,←Complex.norm_mul_cos_arg z,←Complex.norm_mul_cos_arg w,
        ←Complex.norm_mul_sin_arg z,←Complex.norm_mul_sin_arg w]
      ring

noncomputable def angles (B : Finset ℂ) (p : ℂ) := B.image (fun z => phase z p)
noncomputable def squaredSpokes (B : Finset ℂ) (p : ℂ) := B.image (fun z => (dist z p)^2)
noncomputable def complexSpectrum (A : Finset ℂ) := A.offDiag.image (fun e => dist e.1 e.2)

theorem angles_card (B : Finset ℂ) (p : ℂ) (r : ℝ) (circle : ∀z∈B,‖z‖=r) :
    (angles B p).card=B.card := by
  classical
  apply card_image_of_injOn
  intro z hz w hw equal
  have identity := polar_square z w
  rw [←phase_difference z w p,equal,sub_self,Real.cos_zero,circle z hz,circle w hw] at identity
  apply dist_eq_zero.mp
  have zero : (dist z w)^2=0 := by nlinarith only [identity]
  have product : dist z w*dist z w=0 := by simpa only [pow_two] using zero
  exact (mul_eq_zero.mp product).elim id id

theorem physical_palette (B : Finset ℂ) (p : ℂ) (r : ℝ) (circle : ∀z∈B,‖z‖=r) :
    palette (r^2+‖p‖^2) (2*r*‖p‖) (angles B p)=squaredSpokes B p := by
  classical
  have law (z : ℂ) (hz : z∈B) :
      (dist z p)^2=r^2+‖p‖^2-2*r*‖p‖*Real.cos (phase z p) := by
    rw [phase_cos,←circle z hz]
    exact polar_square z p
  ext d
  constructor
  · intro hd
    obtain ⟨t,ht,eq⟩ := mem_image.mp hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨z,hz,(law z hz).trans eq⟩
  · intro hd
    obtain ⟨z,hz,eq⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨phase z p,mem_image_of_mem _ hz,(law z hz).symm.trans eq⟩

theorem internal_cosines_bound (A B : Finset ℂ) (sub : B⊆A) (p : ℂ) (r : ℝ) (rp : 0<r)
    (circle : ∀z∈B,‖z‖=r) : (chordCosines (angles B p)).card≤(complexSpectrum A).card := by
  classical
  let f (d : ℝ) := (2*r^2-d^2)/(2*r^2)
  have contained : chordCosines (angles B p) ⊆ (complexSpectrum A).image f := by
    intro c hc
    obtain ⟨⟨t,u⟩,pair,eq⟩ := mem_image.mp hc
    obtain ⟨ht,hu,ne⟩ := mem_offDiag.mp pair
    obtain ⟨z,hz,zt⟩ := mem_image.mp ht
    obtain ⟨w,hw,wu⟩ := mem_image.mp hu
    have zw : z≠w := by intro same; subst w; exact ne (zt.symm.trans wu)
    have hit : dist z w∈complexSpectrum A := mem_image.mpr ⟨(z,w),mem_offDiag.mpr ⟨sub hz,sub hw,zw⟩,rfl⟩
    refine mem_image.mpr ⟨dist z w,hit,?_⟩
    have identity := polar_square z w
    rw [←phase_difference z w p,zt,wu,circle z hz,circle w hw] at identity
    change Real.cos (t-u)=c at eq
    rw [eq] at identity
    change (2*r^2-(dist z w)^2)/(2*r^2)=c
    apply (div_eq_iff (by positivity : 2*r^2≠0)).2
    nlinarith only [identity]
  exact (card_le_card contained).trans card_image_le

/-- The source and target are actual complex Euclidean site sets.
Both observed spoke palettes use the same arbitrary cocircular core. -/
theorem complex_spoke_overlap (A B : Finset ℂ) (sub : B⊆A) (r : ℝ) (rp : 0<r)
    (circle : ∀z∈B,‖z‖=r) (p q : ℂ) (pp : p≠0) (qp : q≠0)
    (different : ‖p‖≠‖q‖) (positive : 0<(complexSpectrum A).card)
    (core : B.card≤3*(complexSpectrum A).card) :
    (squaredSpokes B p ∩ squaredSpokes B q).card^3*B.card^2≤(220:ℕ)^3*(complexSpectrum A).card^4 := by
  classical
  have ppos := norm_pos_iff.mpr pp
  have qpos := norm_pos_iff.mpr qp
  have constants : r^2+‖p‖^2≠r^2+‖q‖^2 := by
    intro eq
    apply different
    exact (sq_eq_sq₀ ppos.le qpos.le).mp (by linarith only [eq])
  have size : (angles B p).card*(angles B q).card≤9*(complexSpectrum A).card^2 := by
    rw [angles_card B p r circle,angles_card B q r circle]
    nlinarith only [Nat.mul_le_mul core core]
  have bounded (w : ℂ) (s : ℝ) (hs : s∈angles B w) : 0≤s ∧ s≤2*Real.pi := by
    obtain ⟨z,_,eq⟩ := mem_image.mp hs
    exact eq ▸ phase_bounds z w
  have result := full_spoke_overlap (r^2+‖p‖^2) (2*r*‖p‖) (r^2+‖q‖^2) (2*r*‖q‖)
    (by positivity) (by positivity) (Or.inl constants) (angles B p) (angles B q) _ positive
    (internal_cosines_bound A B sub p r rp circle) (internal_cosines_bound A B sub q r rp circle)
    size (bounded p) (bounded q)
  rw [physical_palette B p r circle,physical_palette B q r circle,angles_card B p r circle,
    angles_card B q r circle] at result
  simpa only [pow_two] using result

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.angles_card
#print axioms Erdos132.CircleSignedGrid.internal_cosines_bound
#print axioms Erdos132.CircleSignedGrid.physical_palette
#print axioms Erdos132.CircleSignedGrid.complex_spoke_overlap
