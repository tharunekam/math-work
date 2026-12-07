import WilsonColorFrame
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
namespace W9061591.WilsonLie
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
private noncomputable def matrixUnit {g : GaugeGroup} (u : g.image) : (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)ˣ where
  val := u.val.val
  inv := star u.val.val
  val_inv := Matrix.mem_unitaryGroup_iff.mp u.val.property
  inv_val := Matrix.mem_unitaryGroup_iff'.mp u.val.property

theorem conjugate_mem {g : GaugeGroup} (u : g.image) {X : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ}
    (hx : X ∈ g.lieAlgebra) : u.val.val * X * star u.val.val ∈ g.lieAlgebra := by
  apply (g.generates _).mpr
  intro t
  obtain ⟨y,hy⟩ := (g.generates _).mp hx t
  refine ⟨u*y*u⁻¹,?_⟩
  change u.val.val * y.val.val * star u.val.val = NormedSpace.exp (t • (u.val.val*X*star u.val.val))
  change y.val.val = NormedSpace.exp (t • X) at hy
  rw [hy, ← smul_mul_assoc, ← mul_smul_comm]
  exact (Matrix.exp_units_conj (matrixUnit u) (t • X)).symm

noncomputable def lieAdjoint {g : GaugeGroup} (u : g.image) : g.lieAlgebra →ₗ[ℝ] g.lieAlgebra where
  toFun X := ⟨u.val.val * X.val * star u.val.val, conjugate_mem u X.property⟩
  map_add' X Y := by
    apply Subtype.ext
    change u.val.val * (X.val+Y.val) * star u.val.val = _
    rw [mul_add,add_mul]; rfl
  map_smul' r X := by
    apply Subtype.ext
    change u.val.val * (r • X.val) * star u.val.val = r • (u.val.val * X.val * star u.val.val)
    rw [mul_smul_comm,smul_mul_assoc]

noncomputable def colorAdjoint {g : GaugeGroup} {m : ℕ}
    (e : Maxwell.Color m ≃ₗ[ℝ] g.lieAlgebra) (u : g.image) : Maxwell.Color m →ₗ[ℝ] Maxwell.Color m :=
  e.symm.toLinearMap.comp ((lieAdjoint u).comp e.toLinearMap)

theorem colorAdjoint_val {g : GaugeGroup} {m : ℕ} (e : Maxwell.Color m ≃ₗ[ℝ] g.lieAlgebra)
    (u : g.image) (c : Maxwell.Color m) :
    (e (colorAdjoint e u c)).val = u.val.val * (e c).val * star u.val.val := by
  change (e (e.symm (lieAdjoint u (e c)))).val = _
  rw [e.apply_symm_apply]
  rfl
end W9061591.WilsonLie
