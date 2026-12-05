import OMAStatements.S_mo_361229
import W29AffineChart
namespace ProfiniteDomain.PointBounds
open Polynomial ProfiniteDomain.GenericLine
universe u
noncomputable section
/-- Apply the large-field estimate for a single generic plane section to
the actual section furnished by the primitive-model Bertini theorem. -/
theorem exists_monic_quotient_point_threshold_of_primitive_model
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra.IsGeometricallyIrreducible k K] {n : ℕ}
    (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ Nat.card F →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨E, _, _, p, hind, hgenerate, hirr⟩ :=
    exists_generic_plane_of_primitive_model t ht y P hP hker hder hgen
  exact exists_monic_quotient_point_threshold_of_generic_plane P hP p hind hgenerate hirr hε

/-- A positive-transcendence-degree geometrically irreducible function field
has a single primitive hypersurface model whose point-count thresholds work
for every tolerance and every finite target field. -/
theorem exists_primitive_model_with_point_threshold
    (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    {z : K} (hz : Transcendental k z) :
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F],
        M ≤ Nat.card F →
        |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
          (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨n, t, y, P, ht, hP, hker, hder, hgen⟩ :=
    Field.exists_primitive_hypersurface_model k K hz
  exact ⟨n, t, y, P, ht, hP, hker, hder, hgen, fun _ hε =>
    exists_monic_quotient_point_threshold_of_primitive_model t ht y P hP hker hder hgen hε⟩

end
end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds
open Polynomial
open scoped nonZeroDivisors
/-- Uniform relative point counts for the given affine algebra itself. The
hypersurface model, the common open, both dimensions, and the exceptional
locus are constructed internally. Only the existence of a transcendental
element is used to select the positive-dimensional case. -/
theorem exists_affine_point_threshold_of_transcendental
    (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    {z : K} (hz : Transcendental k z) :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
        M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ) ^ (d + 1) - 1| ≤ ε := by
  classical
  obtain ⟨d, t, y, P, ht, hP, hker, _hder, hgen, hpoints⟩ :=
    exists_primitive_model_with_point_threshold k K hz
  exact ⟨d, affine_point_threshold_of_monic_model k K A t ht y P hP hker hgen hpoints⟩

end ProfiniteDomain.PointBounds

#print axioms ProfiniteDomain.PointBounds.exists_monic_quotient_point_threshold_of_primitive_model

#print axioms ProfiniteDomain.PointBounds.exists_primitive_model_with_point_threshold

#print axioms ProfiniteDomain.PointBounds.exists_affine_point_threshold_of_transcendental

open Lean Elab Command in
run_cmd do
  -- The checker has just elaborated this module's original declarations. Use
  -- its private kernel environment before serializing proofs as imported data.
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let entries := kernel.constants.foldStage2 (fun acc n ci => acc.push (n, ci)) #[]
  let mut rows : Array Json := #[]
  for (n, ci) in entries do
    let deps := ci.getUsedConstantsAsSet.toArray.qsort Name.lt
    let relevant := deps.filter fun d => match env.getModuleIdxFor? d with
      | none => true
      | some idx => (env.allImportedModuleNames[idx.toNat]!).toString.startsWith "W29"
    let loc ← findDeclarationRanges? n
    let positions := loc.map fun r => #[r.range.pos.line, r.range.pos.column,
        r.range.endPos.line, r.range.endPos.column,
        r.selectionRange.pos.line, r.selectionRange.pos.column]
    rows := rows.push <| Json.mkObj [
      ("name", toJson n.toString), ("source", toJson positions),
      ("dependencies", toJson (relevant.map Name.toString))]
  logInfo <| "W29_DEPENDENCY_GRAPH " ++ (Json.mkObj [
    ("module", toJson env.mainModule.toString), ("rows", toJson rows)]).compress
