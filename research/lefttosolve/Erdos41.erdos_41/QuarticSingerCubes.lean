module
prelude
public import QuarticSingerFibers

@[expose] public section
namespace Erdos41.QuarticSingerCubes
open Lean.Grind Erdos41.QuarticSingerCoset Erdos41.QuarticSingerFibers
variable {K : Type} [Field K] {σ : Cycle K}

private theorem nonzero_mul {x y : K} (hx : x≠0) (hy : y≠0) : x*y≠0 :=
  fun h => (Field.of_mul_eq_zero h).elim hx hy

private theorem cancel_left {u x y : K} (uz : u≠0) (e : u*x=u*y) : x=y := by
  have h : u*(x-y)=0 := by grind only
  have z := (Field.of_mul_eq_zero h).resolve_left uz
  grind only

private theorem map_nonzero {x : K} (hx : x≠0) : σ.map x≠0 := by
  intro h
  have e := congrArg (fun a => σ.map (σ.map (σ.map a))) h
  exact hx (by simpa only [σ.zero,σ.fourth] using e)

private theorem nonscalar_nonzero {x : K} (xn : ¬Fixed σ x) : x≠0 := by
  intro eq
  apply xn
  rw [eq]
  exact σ.zero

private def invariant (σ : Cycle K) : Quot (Equivalent σ) → K :=
  Quot.lift (fun x => σ.map x*x⁻¹) (by
    rintro x y ⟨k,kf,kn,e⟩
    rcases Classical.em (y=0) with yz|yn
    · have xz : x=0 := by grind only
      rw [xz,yz]
    · have xn : x≠0 := e ▸ nonzero_mul kn yn
      have ix := Field.inv_mul_cancel xn
      have iy := Field.inv_mul_cancel yn
      have se := congrArg σ.map e
      rw [σ.mul,kf] at se
      apply cancel_left (nonzero_mul xn yn)
      grind only)

theorem nonscalar_moves_class {x d : K} (xn : x≠0) (dn : ¬Fixed σ d) :
    cls σ x≠cls σ (d*x) := by
  intro e
  have inv := congrArg (invariant σ) e
  change σ.map x*x⁻¹=σ.map (d*x)*(d*x)⁻¹ at inv
  rw [σ.mul] at inv
  have dxn := nonzero_mul (nonscalar_nonzero dn) xn
  have ix := Field.inv_mul_cancel xn
  have id := Field.inv_mul_cancel dxn
  apply dn
  unfold Fixed
  apply cancel_left (map_nonzero (σ:=σ) xn)
  grind only

private theorem axis {θ l x i j : K} (tq : ¬Quadratic σ θ)
    (xn : x≠0) (inF : ¬Fixed σ i) (jnF : ¬Fixed σ j)
    (p0 : Plane σ θ x) (pi : Plane σ θ (i*x))
    (pj : Plane σ θ (j*x)) (pij : Plane σ θ (i*(j*x)))
    (q0 : Plane σ θ (l*x)) (qi : Plane σ θ (l*(i*x)))
    (qj : Plane σ θ (l*(j*x))) (qij : Plane σ θ (l*(i*(j*x)))) :
    Quadratic σ l := by
  apply Classical.byContradiction
  intro lq
  let a : Site σ θ l := ⟨x,xn,p0,q0⟩
  let b : Site σ θ l := ⟨i*x,nonzero_mul (nonscalar_nonzero inF) xn,pi,qi⟩
  let c : Site σ θ l := ⟨j*x,nonzero_mul (nonscalar_nonzero jnF) xn,pj,qj⟩
  let d : Site σ θ l := ⟨i*(j*x),nonzero_mul (nonscalar_nonzero inF) c.nz,pij,qij⟩
  have ep : a.val*a.val*d.val=1*(a.val*b.val*c.val) := by
    change x*x*(i*(j*x))=1*(x*(i*x)*(j*x))
    grind only
  have per := transverse_fiber_b3 tq lq σ.one (Ne.symm (Field.zero_ne_one (α:=K))) a a d a b c ep
  have mem := per.cons_inv.mem_iff.mp (show cls σ a.val∈[cls σ a.val,cls σ d.val] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem.elim (nonscalar_moves_class xn inF) (nonscalar_moves_class xn jnF)

/-- A projective cube in the whole quartic polynomial plane, with each
direction projectively nontrivial, lies in the distinguished quadratic
coset. Repeated directions and coincident vertices are allowed. -/
theorem plane_cube {θ x h i j : K} (tq : ¬Quadratic σ θ) (xn : x≠0)
    (hn : ¬Fixed σ h) (inF : ¬Fixed σ i) (jn : ¬Fixed σ j)
    (p : Plane σ θ x) (ph : Plane σ θ (h*x)) (pi : Plane σ θ (i*x))
    (pj : Plane σ θ (j*x)) (phi : Plane σ θ (h*(i*x)))
    (phj : Plane σ θ (h*(j*x))) (pij : Plane σ θ (i*(j*x)))
    (phij : Plane σ θ (h*(i*(j*x)))) :
    Quadratic σ h ∧ Quadratic σ i ∧ Quadratic σ j ∧
      ∃ k, Quadratic σ k ∧ x=center σ θ*k := by
  have hh := axis tq xn inF jn p pi pj pij ph phi phj phij
  have switch (a b c : K) : a*(b*c)=b*(a*c) := by grind only
  have hi := axis (l:=i) tq xn hn jn p ph pj phj pi (by rwa [switch i h]) pij (by rwa [switch i h])
  have hj := axis (l:=j) tq xn hn inF p ph pi phi pj (by rwa [switch j h]) (by rwa [switch j i])
    (by rwa [switch j h,switch j i])
  exact ⟨hh,hi,hj,quadratic_shift_coset tq hh hn p ph⟩

end Erdos41.QuarticSingerCubes
#print axioms Erdos41.QuarticSingerCubes.nonscalar_moves_class
#print axioms Erdos41.QuarticSingerCubes.plane_cube
