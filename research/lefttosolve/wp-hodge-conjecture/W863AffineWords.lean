import W863SimplexFaces
import Mathlib.Tactic.FunProp

/-! Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

/-- Reindexing target coordinates is a linear operation on the ambient
vectors; it therefore acts separately on every word vertex. -/
theorem mix_post {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n)
    (u : BarySimplex j) :
    _root_.stdSimplex.map f (mix v u) = mix (fun i => _root_.stdSimplex.map f (v i)) u := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ a, u.val a • (v a).val) =
    ∑ a, u.val a • FunOnFinite.linearMap ℝ ℝ f (v a).val
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

theorem map_mean {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n) :
    _root_.stdSimplex.map f (mean v) = mean (fun i => _root_.stdSimplex.map f (v i)) :=
  mix_post f v _

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

theorem evaluate_under_face {j n : ℕ} (s : Simplex (n+1) E) (v : Fin (j+1) → BarySimplex n)
    (i : Fin (n+2)) :
    evaluate (simplexFace s i) v = evaluate s (fun a => _root_.stdSimplex.map i.succAbove (v a)) :=
  ContinuousMap.ext fun u => congrArg s (mix_post i.succAbove v u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

theorem realize_inside {j n : ℕ} {X : Set E} (s : Simplex n E) (inside : ∀ u, s u ∈ X)
    (c : (Fin (j+1) → BarySimplex n) →₀ ℚ) : ChainIn X (realize s j c) := by
  classical
  intro t ht u
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := evaluate s) (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact inside (mix v u)

end W863AffineWords
