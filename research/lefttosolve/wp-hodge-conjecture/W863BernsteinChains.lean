import W863Bernstein
import W863ChartTransport

/-! A fixed positive Bernstein degree induces a map on all registered rational chains.
Its value on a simplex is its polynomial approximant followed by a fixed map.
Coefficients of coincident output simplices add; support arguments only take
preimages of nonzero output coefficients. -/

namespace W863BernsteinChains

open OMA.S_wp_hodge_conjecture W863Bernstein
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

noncomputable def image (j : ℕ) (hm : 0 < m) (R : C(E, F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => R.comp (approxSimplex hm s))

omit [NormedSpace ℝ F] in
theorem image_single (j : ℕ) (hm : 0 < m) (R : C(E, F)) (s : Simplex j E) (q : ℚ) :
    image j hm R (Finsupp.single s q) = Finsupp.single (R.comp (approxSimplex hm s)) q :=
  Finsupp.mapDomain_single

omit [NormedSpace ℝ F] in
theorem image_boundary (j : ℕ) (hm : 0 < m) (R : C(E, F)) (b : Chain (j+1) E) :
    boundary j (image (j+1) hm R b) = image j hm R (boundary j b) := by
  have faces (s : Simplex (j+1) E) (i : Fin (j+2)) :
      R.comp (approxSimplex hm (simplexFace s i)) = simplexFace (R.comp (approxSimplex hm s)) i := by
    rw [← approxSimplex_face, W863ChartTransport.push_face]
  have eqn : (boundary j).comp (image (j+1) hm R) = (image j hm R).comp (boundary j) := by
    apply Finsupp.lhom_ext
    intro s q
    simp only [LinearMap.comp_apply, image_single, boundary, Finsupp.linearCombination_single,
      map_smul, map_sum, faces]
  exact DFunLike.congr_fun eqn b

omit [NormedSpace ℝ F] in
theorem image_preimage {j : ℕ} (hm : 0 < m) (R : C(E, F)) (b : Chain j E)
    (t : Simplex j F) (ht : image j hm R b t ≠ 0) :
    ∃ s, b s ≠ 0 ∧ R.comp (approxSimplex hm s) = t := by
  classical
  obtain ⟨s, hs, eqn⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun s : Simplex j E => R.comp (approxSimplex hm s))
      (s := b) (Finsupp.mem_support_iff.mpr ht))
  exact ⟨s, Finsupp.mem_support_iff.mp hs, eqn⟩

theorem image_smooth {j : ℕ} (hm : 0 < m) (R : C(E, F)) (hr : ContDiff ℝ ∞ R)
    (b : Chain j E) : IsSmoothChain (image j hm R b) := by
  intro t ht
  obtain ⟨s, _, rfl⟩ := image_preimage hm R b t ht
  obtain ⟨g, hg, he⟩ := approxSimplex_smooth hm s
  exact ⟨R ∘ g, fun r => (contDiff_infty.mp hr r).comp (hg r), fun x => congrArg R (he x)⟩

omit [NormedSpace ℝ F] in
theorem image_supported {j : ℕ} (hm : 0 < m) (R : C(E, F)) {U : Set E} {X : Set F}
    (hr : Set.MapsTo R U X) (b : Chain j E)
    (inside : ∀ s, b s ≠ 0 → ∀ x, approxSimplex hm s x ∈ U) :
    ChainIn X (image j hm R b) := by
  intro t ht x
  obtain ⟨s, hs, rfl⟩ := image_preimage hm R b t ht
  exact hr (inside s hs x)

end W863BernsteinChains
