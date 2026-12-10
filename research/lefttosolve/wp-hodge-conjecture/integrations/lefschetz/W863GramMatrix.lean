import W863PolarizedLifting
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Computing the rational Gram inverse from the restriction of a polarization
to a kernel with a chosen basis. No inverse matrix is a hypothesis. -/
namespace W863GramMatrix

open W863PolarizedLifting (Vec act project)
open scoped BigOperators Matrix

abbrev Mat (n m : ℕ) := _root_.Matrix (Fin n) (Fin m) ℚ

/-- Identify the core recursive rational dot product with Mathlib matrix action. -/
theorem act_eq_mulVec {n m : ℕ} (A : Mat n m) (x : Vec m) : act A x = A *ᵥ x := by
  funext i
  change act A x i = ∑ j, A i j * x j
  induction m with
  | zero =>
    exact (show act A x i = 0 from rfl).trans (by simp)
  | succ m ih =>
    let B : Mat n m := fun l j => A l j.succ
    let y : Vec m := fun j => x j.succ
    calc
      act A x i = A i 0 * x 0 + act B y i := rfl
      _ = A i 0 * x 0 + ∑ j, B i j * y j :=
        congrArg (fun t : ℚ => A i 0 * x 0 + t) (ih B y)
      _ = ∑ j, A i j * x j := by
        change A i 0 * x 0 + (∑ j : Fin m, A i j.succ * x j.succ) = _
        exact (Fin.sum_univ_succ (fun j : Fin (m + 1) => A i j * x j)).symm

theorem act_act {n m r : ℕ} (A : Mat n m) (B : Mat m r) (x : Vec r) :
    act A (act B x) = act (A * B) x := by
  simp only [act_eq_mulVec, Matrix.mulVec_mulVec]

variable {n r : ℕ} {K : Submodule ℚ (Vec n)}

/-- Kernel vectors as columns in the standard ambient rational coordinates. -/
noncomputable def columns (b : Module.Basis (Fin r) ℚ K) : Mat n r :=
  LinearMap.toMatrix b (Pi.basisFun ℚ (Fin n)) K.subtype

theorem columns_apply (b : Module.Basis (Fin r) ℚ K) (i : Fin n) (j : Fin r) :
    columns b i j = (b j : Vec n) i := by
  exact (LinearMap.toMatrix_apply b (Pi.basisFun ℚ (Fin n)) K.subtype i j).trans
    (Pi.basisFun_repr ℚ (Fin n) (K.subtype (b j)) i)

theorem columns_act_repr (b : Module.Basis (Fin r) ℚ K) (v : K) :
    act (columns b) (b.repr v) = (v : Vec n) := by
  rw [act_eq_mulVec]
  have h := LinearMap.toMatrix_mulVec_repr b (Pi.basisFun ℚ (Fin n)) K.subtype v
  exact funext fun i => (congrFun h i).trans (Pi.basisFun_repr ℚ (Fin n) (v : Vec n) i)

/-- Rows of the ambient pairing evaluated on the kernel basis in its first argument. -/
noncomputable def covectors (Q : LinearMap.BilinForm ℚ (Vec n))
    (b : Module.Basis (Fin r) ℚ K) : Mat r n :=
  (columns b).transpose * LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin n)) Q

theorem covectors_act (Q : LinearMap.BilinForm ℚ (Vec n))
    (b : Module.Basis (Fin r) ℚ K) (x : Vec n) (i : Fin r) :
    act (covectors Q b) x i = Q (b i : Vec n) x := by
  rw [act_eq_mulVec, covectors, ← Matrix.mulVec_mulVec]
  have repr (v : Vec n) : ⇑((Pi.basisFun ℚ (Fin n)).repr v) = v :=
    funext (Pi.basisFun_repr ℚ (Fin n) v)
  have col : (columns b).transpose i = (b i : Vec n) := funext fun j => columns_apply b j i
  change ((columns b).transpose i) ⬝ᵥ _ = _
  rw [col]
  simpa only [repr] using (LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec
    (Pi.basisFun ℚ (Fin n)) Q (b i : Vec n) x).symm

theorem gram_eq (Q : LinearMap.BilinForm ℚ (Vec n)) (b : Module.Basis (Fin r) ℚ K) :
    covectors Q b * columns b = LinearMap.BilinForm.toMatrix b (Q.restrict K) := by
  have restrict_eq : Q.restrict K = Q.comp K.subtype K.subtype :=
    LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  rw [restrict_eq]
  exact (LinearMap.BilinForm.toMatrix_comp (Pi.basisFun ℚ (Fin n)) b Q K.subtype K.subtype).symm

/-- Mathlib's nonsingular matrix inverse, computed over the rationals. -/
noncomputable def gramInverse (Q : LinearMap.BilinForm ℚ (Vec n))
    (b : Module.Basis (Fin r) ℚ K) : Mat r r := (covectors Q b * columns b)⁻¹

/-- The actual two inverse identities used by the core Gram projection. -/
theorem inverse_actions (Q : LinearMap.BilinForm ℚ (Vec n)) (b : Module.Basis (Fin r) ℚ K)
    (hQ : (Q.restrict K).Nondegenerate) :
    (∀ t : Vec r, act (covectors Q b) (act (columns b) (act (gramInverse Q b) t)) = t) ∧
    (∀ t : Vec r, act (gramInverse Q b) (act (covectors Q b) (act (columns b) t)) = t) := by
  have det : IsUnit (covectors Q b * columns b).det := by
    rw [gram_eq]
    exact isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hQ)
  have right : (covectors Q b * columns b) * gramInverse Q b = 1 :=
    Matrix.mul_nonsing_inv _ det
  have left : gramInverse Q b * (covectors Q b * columns b) = 1 :=
    Matrix.nonsing_inv_mul _ det
  constructor
  · intro t
    rw [act_act (covectors Q b) (columns b), act_act, right, act_eq_mulVec, Matrix.one_mulVec]
  · intro t
    rw [act_act (covectors Q b) (columns b), act_act, left, act_eq_mulVec, Matrix.one_mulVec]

/-- The Gram formula gives an idempotent with orthogonal image, killing the
entire kernel span, starting only from a nondegenerate restricted pairing. -/
theorem projection (Q : LinearMap.BilinForm ℚ (Vec n)) (b : Module.Basis (Fin r) ℚ K)
    (hQ : (Q.restrict K).Nondegenerate) :
    let P := project (columns b) (covectors Q b) (gramInverse Q b)
    (∀ x, P (P x) = P x) ∧ (∀ x, ∀ y : K, Q (y : Vec n) (P x) = 0) ∧
      ∀ v : K, P (v : Vec n) = fun _ => 0 := by
  obtain ⟨hr, hl⟩ := inverse_actions Q b hQ
  let P := project (columns b) (covectors Q b) (gramInverse Q b)
  refine ⟨W863PolarizedLifting.project_idempotent _ _ _ hr, ?_, ?_⟩
  · intro x y
    let f : K →ₗ[ℚ] ℚ := (Q.flip (P x)).comp K.subtype
    have zero : f = 0 := b.ext fun i => (covectors_act Q b (P x) i).symm.trans
      (congrFun (W863PolarizedLifting.project_orthogonal _ _ _ hr x) i)
    exact congrArg (fun L : K →ₗ[ℚ] ℚ => L y) zero
  · intro v
    rw [← columns_act_repr b v]
    exact W863PolarizedLifting.project_kills_kernel _ _ _ hl (b.repr v)

end W863GramMatrix
