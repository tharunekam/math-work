import W863Veronese
import W863SegreClosed

/-! In ordered tensor coordinates the quadratic Veronese image is cut out
inside the Segre square by the linear equations interchanging the two
indices. Squaring each detecting covector preserves the same support bound. -/
namespace W863Veronese

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1 W863LinearPlanes
open W863SegreCalculus W863SegreFactors W863SegreAvoidance
open scoped BigOperators

variable {n k : ℕ}

def SymmetricTensor (u : Coordinates (dim n n)) : Prop :=
  ∀ i j : Fin (n+1), entry u i j = entry u j i

theorem symmetric_square (z : Coordinates n) : SymmetricTensor (tensor z z) := by
  intro i j
  simpa only [entry, tensor_apply] using mul_comm (z i) (z j)

private theorem symmetric_scaled {u v : Coordinates (dim n n)} (hv : SymmetricTensor v)
    (a : ℂ) (h : ∀ p, u p = a * v p) : SymmetricTensor u := by
  intro i j
  exact (h (index n n (i,j))).trans
    ((congrArg (fun t => a * t) (hv i j)).trans (h (index n n (j,i))).symm)

/-- The two factors of a nonzero symmetric rank-one tensor give the same
projective point. This uses one pivot and does not require extracting roots. -/
theorem equal_factors {z w : Coordinates n} (hz : z ≠ 0) (hw : w ≠ 0)
    (symmetric : SymmetricTensor (tensor z w)) : projPt w = projPt z := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have cross (j : Fin (n+1)) : z i * w j = z j * w i := by
    simpa only [entry, tensor_apply] using symmetric i j
  have wi : w i ≠ 0 := by
    intro zero
    apply hw
    funext j
    exact (mul_eq_zero.mp ((cross j).trans (by rw [zero, mul_zero]))).resolve_left hi
  apply (projPt_eq_iff hw hz).mpr
  refine ⟨w i / z i, div_ne_zero wi hi, fun j => ?_⟩
  calc
    w j = (z j * w i) / z i := (eq_div_iff hi).mpr ((mul_comm _ _).trans (cross j))
    _ = (w i / z i) * z j := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

noncomputable def symmetryEquation (p : Fin (n+1) × Fin (n+1)) :
    MvPolynomial (Fin (dim n n + 1)) ℂ :=
  MvPolynomial.X (index n n p) - MvPolynomial.X (index n n (p.2,p.1))

theorem symmetryEquation_homogeneous (p : Fin (n+1) × Fin (n+1)) :
    (symmetryEquation p).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X ℂ _).sub (MvPolynomial.isHomogeneous_X ℂ _)

theorem eval_symmetryEquation (u : Coordinates (dim n n)) (i j : Fin (n+1)) :
    MvPolynomial.eval u (symmetryEquation (i,j)) = entry u i j - entry u j i := by
  simp only [symmetryEquation, map_sub, MvPolynomial.eval_X, entry]

/-- All defining equations of the Segre square may be retained. The extra
linear equations make its two factors coincide projectively. -/
theorem projAlg_image {X : Set (HSpace n)} (hX : ProjAlg n X) :
    ProjAlg (dim n n) (image X) := by
  obtain ⟨P, homogeneous, productLocus⟩ := W863SegreClosed.projAlg_product hX hX
  obtain ⟨_, _, source⟩ := hX
  refine ⟨P ∪ Set.range (@symmetryEquation n), ?_, ?_⟩
  · rintro f (hf | ⟨p, rfl⟩)
    · exact homogeneous f hf
    · exact ⟨1, symmetryEquation_homogeneous p⟩
  · intro M
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl, _⟩ := (source x).mp hx
      have pair : matrixTensor (projPt z) (projPt z) ∈ W863SegreProduct.image X X :=
        ⟨projPt z, hx, projPt z, hx, rfl⟩
      obtain ⟨u, hu, point, old⟩ := (productLocus _).mp pair
      have square : projPt u = projPt (tensor z z) := point.trans (projPt_tensor z z).symm
      obtain ⟨a, _, scaled⟩ := (projPt_eq_iff hu (tensor_ne_zero hz hz)).mp square
      have symmetric := symmetric_scaled (symmetric_square z) a scaled
      refine ⟨u, hu, point, ?_⟩
      rintro f (hf | ⟨⟨i,j⟩, rfl⟩)
      · exact old f hf
      · exact (eval_symmetryEquation u i j).trans (sub_eq_zero.mpr (symmetric i j))
    · rintro ⟨u, hu, point, vanishes⟩
      have pair : projPt u ∈ W863SegreProduct.image X X :=
        (productLocus _).mpr ⟨u, hu, rfl, fun f hf => vanishes f (Or.inl hf)⟩
      have symmetric : SymmetricTensor u := fun i j => sub_eq_zero.mp
        ((eval_symmetryEquation u i j).symm.trans (vanishes _ (Or.inr ⟨(i,j), rfl⟩)))
      obtain ⟨x, hx, y, hy, product⟩ := pair
      obtain ⟨z, hz, rfl, _⟩ := (source x).mp hx
      obtain ⟨w, hw, rfl, _⟩ := (source y).mp hy
      have eqn : projPt (tensor z w) = projPt u := (projPt_tensor z w).trans product
      obtain ⟨a, _, scaled⟩ := (projPt_eq_iff (tensor_ne_zero hz hw) hu).mp eqn
      have same := equal_factors hz hw (symmetric_scaled symmetric a scaled)
      refine ⟨projPt z, hx, ?_⟩
      exact (congrArg (matrixTensor (projPt z)) same.symm).trans (product.trans point)

theorem projAlg_plane (W : Submodule ℂ (Coordinates n)) : ProjAlg (dim n n) (plane W) :=
  projAlg_image (projAlg_projectivize W)

theorem projAlg_variety (n : ℕ) : ProjAlg (dim n n) (variety n) :=
  projAlg_plane (⊤ : Submodule ℂ (Coordinates n))

/-- A row distinguishing z gives a row of the same family index
distinguishing z⊗z, because its value there is the square of its old value. -/
theorem smallSupport_image {X : Set (HSpace n)} (hX : SmallSupport n k X) :
    SmallSupport (dim n n) k (image X) := by
  obtain ⟨L, detects⟩ := hX.2
  obtain ⟨_, _, source⟩ := hX.1
  refine ⟨projAlg_image hX.1, fun i => tensor (L i) (L i), ?_⟩
  intro u hu member
  obtain ⟨x, hx, product⟩ := member
  obtain ⟨z, hz, rfl, _⟩ := (source x).mp hx
  have point : projPt u = projPt (tensor z z) := product.symm.trans (projPt_tensor z z).symm
  obtain ⟨a, ha, scaled⟩ := (projPt_eq_iff hu (tensor_ne_zero hz hz)).mp point
  obtain ⟨i, hi⟩ := detects z hz hx
  refine ⟨i, ?_⟩
  change dot (tensor (L i) (L i)) u ≠ 0
  rw [dot_scaled _ _ _ a scaled, dot_tensor]
  exact mul_ne_zero ha (mul_ne_zero hi hi)

theorem smallSupport_plane (W : Submodule ℂ (Coordinates n)) (hr : Module.finrank ℂ W ≤ k+1) :
    SmallSupport (dim n n) k (plane W) :=
  smallSupport_image (small_of_rank_le W hr)

end W863Veronese
