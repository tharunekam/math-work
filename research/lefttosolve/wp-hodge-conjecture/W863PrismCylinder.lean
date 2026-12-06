import W863PrismTransport
import W863PrismCoordinates
import W863BernsteinNatural
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! The retracted Bernstein interpolation gives one genuine simplicial cylinder,
also on degenerate singular simplices. Its standard prisms have explicit affine
coordinates, so smoothness and support can be checked separately. -/
namespace W863PrismCylinder

open CategoryTheory MonoidalCategory Simplicial Opposite
open OMA.S_wp_hodge_conjecture W863SingularSimplex
open W863BernsteinNatural W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

noncomputable def evaluate (hm : 0 < m) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) : Simplex p E :=
  simplex R hR s (W863Bernstein.approxSimplex hm s) id time

theorem evaluate_apply (hm : 0 < m) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) (y : BarySimplex p) :
    evaluate hm R hR s time y = R (blend ((_root_.stdSimplex.map time y).val 1)
      (s y) (W863Bernstein.approxSimplex hm s y)) := by
  change R (blend _ (s (_root_.stdSimplex.map id y)) _) = _
  rw [_root_.stdSimplex.map_id_apply]

theorem evaluate_pulled (hm : 0 < m) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    evaluate hm R hR (s.comp (vertexMap v)) time =
      simplex R hR s (W863Bernstein.approxSimplex hm s) v time := by
  apply ContinuousMap.ext
  intro y
  calc
    _ = R (blend ((_root_.stdSimplex.map time y).val 1) ((s.comp (vertexMap v)) y)
        (W863Bernstein.approxSimplex hm (s.comp (vertexMap v)) y)) := evaluate_apply ..
    _ = _ := congrArg (fun b : Simplex q E => R (blend ((_root_.stdSimplex.map time y).val 1)
      ((s.comp (vertexMap v)) y) (b y))) (approxSimplex_map hm v s).symm

theorem evaluate_map (hm : 0 < m) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (p+1) → Fin 2) :
    evaluate hm R hR (s.comp (vertexMap v)) (time ∘ v) =
      (evaluate hm R hR s time).comp (vertexMap v) := by
  apply ContinuousMap.ext
  intro y
  change evaluate _ _ _ _ _ y = evaluate _ _ _ _ _ (_root_.stdSimplex.map v y)
  rw [evaluate_apply, evaluate_apply, ← approxSimplex_map, _root_.stdSimplex.map_comp_apply]

/-- The time coordinate of the cylinder comes from the second simplicial factor. -/
noncomputable def cylinder (hm : 0 < m) (R : E → E) (hR : Continuous R) :
    singularSet E ⊗ Δ[1] ⟶ singularSet E where
  app q := ↾fun st => (simplexEquiv q.unop.len E).symm
    (evaluate hm R hR (simplexEquiv _ E st.1) (fun k => st.2 k))
  naturality A B θ := by
    ext st : 1
    apply (simplexEquiv B.unop.len E).injective
    change simplexEquiv _ E ((simplexEquiv _ E).symm (evaluate hm R hR
      (simplexEquiv _ E ((singularSet E).map θ st.1)) (fun k => st.2 (θ.unop k)))) =
      simplexEquiv _ E ((singularSet E).map θ ((simplexEquiv _ E).symm
        (evaluate hm R hR (simplexEquiv _ E st.1) (fun k => st.2 k))))
    rw [Equiv.apply_symm_apply, simplexEquiv_map, simplexEquiv_map, Equiv.apply_symm_apply]
    exact evaluate_map hm R hR _ θ.unop _

noncomputable def homotopy (hm : 0 < m) (R : E → E) (hR : Continuous R) :
    SSet.Homotopy (SSet.ι₀ ≫ cylinder hm R hR) (SSet.ι₁ ≫ cylinder hm R hR) where
  h := cylinder hm R hR
  h₀ := rfl
  h₁ := rfl
  rel := by
    ext q x : 2
    exact False.elim x.1.2

noncomputable def spatial {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin (p+1) :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1 k

noncomputable def temporal {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin 2 :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2 k

/-- The signed sum uses exactly these standard affine simplices. -/
theorem piece_eq (hm : 0 < m) (R : E → E) (hR : Continuous R)
    {p : ℕ} (i : Fin (p+1)) (s : Simplex p E) :
    W863PrismTransport.piece (homotopy hm R hR) i s =
      simplex R hR s (W863Bernstein.approxSimplex hm s) (spatial i) (temporal i) := by
  let α := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1
  change simplexEquiv _ E ((simplexEquiv _ E).symm (evaluate hm R hR
    (simplexEquiv _ E ((SSet.yonedaEquiv.symm ((simplexEquiv p E).symm s)).app _ α))
    (temporal i))) = _
  rw [Equiv.apply_symm_apply, ← SSet.stdSimplex.map_objEquiv_op_apply, simplexEquiv_map,
    Equiv.apply_symm_apply]
  exact evaluate_pulled hm R hR s (spatial i) (temporal i)

private theorem constant_mass {q : ℕ} (a : Fin 2) (y : BarySimplex q) :
    (_root_.stdSimplex.map (fun _ : Fin (q+1) => a) y).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (q+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a = 1 <;> simp [h, y.property.2]

theorem zero_simplex (hm : 0 < m) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₀ ≫ cylinder hm R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp s := by
  change simplexEquiv _ E ((simplexEquiv _ E).symm
    (evaluate hm R R.continuous (simplexEquiv _ E ((simplexEquiv p E).symm s))
      (fun _ => (0 : Fin 2)))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp only [hn, if_false, blend_zero, ContinuousMap.comp_apply]

theorem one_simplex (hm : 0 < m) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₁ ≫ cylinder hm R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp (W863Bernstein.approxSimplex hm s) := by
  change simplexEquiv _ E ((simplexEquiv _ E).symm
    (evaluate hm R R.continuous (simplexEquiv _ E ((simplexEquiv p E).symm s))
      (fun _ => (1 : Fin 2)))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  simp only [if_pos rfl, blend_one, ContinuousMap.comp_apply]

end W863PrismCylinder
