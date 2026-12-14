import W863CarrierNaturality
import W863AffineWords

/-! Chain-level rounding in the actual registered rational chain model.
The map is defined on every simplex, and sends sufficiently small supported
chains into the same clique carrier. Cancellation of equal rounded simplices
does not create new support. -/
namespace W863CarrierChains

open OMA.S_wp_hodge_conjecture W863RipsRealization

variable {ι : Type*} [Fintype ι]

noncomputable def roundSimplex {j : ℕ} (q : Point ι → ι)
    (s : Simplex j (Point ι)) : Simplex j (Point ι) :=
  ⟨_root_.stdSimplex.map (fun a => q (s (_root_.stdSimplex.vertex a))),
    _root_.stdSimplex.continuous_map _⟩

theorem round_face {j : ℕ} (q : Point ι → ι)
    (s : Simplex (j+1) (Point ι)) (i : Fin (j+2)) :
    roundSimplex q (simplexFace s i) = simplexFace (roundSimplex q s) i := by
  apply ContinuousMap.ext
  intro x
  exact W863CarrierNaturality.rounding_natural i.succAbove q s x

noncomputable def roundChain (j : ℕ) (q : Point ι → ι) :
    Chain j (Point ι) →ₗ[ℚ] Chain j (Point ι) :=
  Finsupp.lmapDomain ℚ ℚ (roundSimplex q)

theorem round_single {j : ℕ} (q : Point ι → ι)
    (s : Simplex j (Point ι)) (a : ℚ) :
    roundChain j q (Finsupp.single s a) =
      Finsupp.single (roundSimplex q s) a :=
  Finsupp.mapDomain_single

theorem round_boundary (j : ℕ) (q : Point ι → ι)
    (b : Chain (j+1) (Point ι)) :
    boundary j (roundChain (j+1) q b) =
      roundChain j q (boundary j b) := by
  have h : (boundary j).comp (roundChain (j+1) q) =
      (roundChain j q).comp (boundary j) := by
    apply Finsupp.lhom_ext
    intro s a
    simp only [LinearMap.comp_apply, round_single, boundary,
      Finsupp.linearCombination_single, map_smul, map_sum, round_face]
  exact DFunLike.congr_fun h b

theorem round_supported {E : Type*} [PseudoMetricSpace E] (c : ι → E)
    (δ ε : ℝ) (q : Point ι → ι)
    (hq : ∀ (t : Point ι), ε < t.val (q t)) {j : ℕ}
    (b : Chain j (Point ι)) (inside : ChainIn (Carrier c δ) b)
    (small : ∀ s, b s ≠ 0 → ∀ x y i, (s x).val i - (s y).val i < ε) :
    ChainIn (Carrier c δ) (roundChain j q b) := by
  classical
  intro t ht x
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := roundSimplex q) (s := b) (Finsupp.mem_support_iff.mpr ht))
  have hsb : b s ≠ 0 := Finsupp.mem_support_iff.mp hs
  intro i k hi hk
  exact inside s hsb x i k
    (W863CarrierRounding.rounded_support ε q hq s (small s hsb) x i hi)
    (W863CarrierRounding.rounded_support ε q hq s (small s hsb) x k hk)

end W863CarrierChains
