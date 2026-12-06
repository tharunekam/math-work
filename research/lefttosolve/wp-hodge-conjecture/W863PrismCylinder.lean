import W863NaturalCylinder

/-! The natural cylinder specialized to the Bernstein approximation of positive
degree. The registered prism and both endpoint descriptions use this same
specialization. -/

namespace W863PrismCylinder

open CategoryTheory MonoidalCategory Simplicial Opposite
open OMA.S_wp_hodge_conjecture W863SingularSimplex
open W863BernsteinNatural W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

noncomputable def bernsteinTransform (hm : 0 < m) : W863NaturalCylinder.Transform E where
  obj := W863Bernstein.approxSimplex hm
  map_obj := approxSimplex_map hm

noncomputable def evaluate (hm : 0 < m) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) : Simplex p E :=
  W863NaturalCylinder.evaluate (bernsteinTransform hm) R hR s time

theorem evaluate_apply (hm : 0 < m) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) (y : BarySimplex p) :
    evaluate hm R hR s time y = R (blend ((_root_.stdSimplex.map time y).val 1)
      (s y) (W863Bernstein.approxSimplex hm s y)) :=
  W863NaturalCylinder.evaluate_apply (bernsteinTransform hm) R hR s time y

theorem evaluate_pulled (hm : 0 < m) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    evaluate hm R hR (s.comp (vertexMap v)) time =
      simplex R hR s (W863Bernstein.approxSimplex hm s) v time :=
  W863NaturalCylinder.evaluate_pulled (bernsteinTransform hm) R hR s v time

theorem evaluate_map (hm : 0 < m) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (p+1) → Fin 2) :
    evaluate hm R hR (s.comp (vertexMap v)) (time ∘ v) =
      (evaluate hm R hR s time).comp (vertexMap v) :=
  W863NaturalCylinder.evaluate_map (bernsteinTransform hm) R hR s v time

noncomputable def cylinder (hm : 0 < m) (R : E → E) (hR : Continuous R) :
    singularSet E ⊗ Δ[1] ⟶ singularSet E :=
  W863NaturalCylinder.cylinder (bernsteinTransform hm) R hR

noncomputable def homotopy (hm : 0 < m) (R : E → E) (hR : Continuous R) :
    SSet.Homotopy (SSet.ι₀ ≫ cylinder hm R hR) (SSet.ι₁ ≫ cylinder hm R hR) :=
  W863NaturalCylinder.homotopy (bernsteinTransform hm) R hR

noncomputable def spatial {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin (p+1) :=
  W863NaturalCylinder.spatial i

noncomputable def temporal {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin 2 :=
  W863NaturalCylinder.temporal i

theorem piece_eq (hm : 0 < m) (R : E → E) (hR : Continuous R)
    {p : ℕ} (i : Fin (p+1)) (s : Simplex p E) :
    W863PrismTransport.piece (homotopy hm R hR) i s =
      simplex R hR s (W863Bernstein.approxSimplex hm s) (spatial i) (temporal i) :=
  W863NaturalCylinder.piece_eq (bernsteinTransform hm) R hR i s

theorem zero_simplex (hm : 0 < m) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₀ ≫ cylinder hm R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp s :=
  W863NaturalCylinder.zero_simplex (bernsteinTransform hm) R s

theorem one_simplex (hm : 0 < m) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₁ ≫ cylinder hm R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp (W863Bernstein.approxSimplex hm s) :=
  W863NaturalCylinder.one_simplex (bernsteinTransform hm) R s

end W863PrismCylinder
