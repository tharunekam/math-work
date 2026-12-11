# Segre projective and complex atlas repairs — 2026-12-11 UTC

Native run 48668448683, job 149587749826, pinned receipt `receipts/48668448683/native-receipt.json` reports three independent compiler failures. This checkpoint repairs only the reported proof sites; no theorem statements, manifest, checker, or axiom audit were altered. The three repaired files are candidates, not verified results.

## W863SegreConnected.lean

Prove the exact finite-rank equality using the already accepted W863ProjectiveAtlas.model_finrank proof pattern before invoking omega on natural arithmetic.

Old blob: `6dad40ebd02c09905b79c6390e3b5841dec6edf2`. Native source SHA-256: `3416bae9b6044b977046a0120c27a646c15db20e88fcf9c2f63f0832399f895e`.

```text
W863SegreConnected.lean:29:4: error: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.
```

## W863ComplexAtlas.lean

Specify the complex evaluation map and its base point before composition, expose the scalar ratio in the pi proof, and use id_eq as in the accepted real atlas proof.

Old blob: `dc3754104e8f8b691d0beef0862edf19b73047c6`. Native source SHA-256: `c5dd1ff6af8793abd7a3c89baeb5fa9a22e7d5f5f2aac777e106184bb06b0d62`.

```text
W863ComplexAtlas.lean:52:4: error: Type mismatch
  DifferentiableAt.comp p ?m.104 dz
has type
  DifferentiableAt ℂ (?m.103 ∘ c.z) p
but is expected to have type
  DifferentiableAt ℂ (fun t => c.z t i) p
W863ComplexAtlas.lean:53:41: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  NontriviallyNormedField (Fin (n + 1))

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
W863ComplexAtlas.lean:53:55: error: Application type mismatch: The argument
  coord j
has type
  DifferentiableAt ℂ (fun t => c.z t j) p
but is expected to have type
  DifferentiableAt (Fin (n + 1)) (c.z p) j
in the application
  DifferentiableAt.div ?m.129 (coord j)
W863ComplexAtlas.lean:120:2: error: Type mismatch: After simplification, term
  transition_smooth c b
 has type
  @ContDiffOn ℂ DenselyNormedField.toNontriviallyNormedField (HChartSpace d) Pi.normedAddCommGroup Pi.normedSpace
    (HChartSpace d) Pi.normedAddCommGroup Pi.normedSpace ∞ (↑(c.chart.symm ≫ₕ b.chart)) (c.chart.symm ≫ₕ b.chart).source
but is expected to have type
  @ContDiffOn ℂ DenselyNormedField.toNontriviallyNormedField (HChartSpace d) Pi.normedAddCommGroup Pi.normedSpace
    (HChartSpace d) Pi.normedAddCommGroup Pi.normedSpace ∞ (↑(c.chart.symm ≫ₕ b.chart))
    (id (c.chart.symm ≫ₕ b.chart).source)
```

## W863SegreDifferential.lean

Avoid the incompatible real scalar-space instance in pointwise inverse/multiplication by differentiating division over the complex field on a pair and restricting scalars before composing with the real-differentiable pair map.

Old blob: `b81c335e8cf6bc20ec7ab7d2bc03329f88af91c6`. Native source SHA-256: `42cbca6fceebce20364c35a86730f7ca26b5ee91bd08f865e336ad038d228d52`.

```text
W863SegreDifferential.lean:24:2: error: Type mismatch: After simplification, term
  DifferentiableAt.mul hf (DifferentiableAt.inv hg h)
 has type
  @DifferentiableAt ℝ DenselyNormedField.toNontriviallyNormedField F inst✝¹.toAddCommGroup inst✝.toModule
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℂ NormedField.toNormedCommRing.toAddCommGroup
    (NormedAlgebra.toNormedSpace ℂ).toModule PseudoMetricSpace.toUniformSpace.toTopologicalSpace (f * g⁻¹) x
but is expected to have type
  @DifferentiableAt ℝ DenselyNormedField.toNontriviallyNormedField F inst✝¹.toAddCommGroup inst✝.toModule
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace ℂ Complex.addCommGroup instInnerProductSpaceRealComplex.toModule
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace (fun y => f y * (g y)⁻¹) x
```

Mathematical significance: the punctured complex coordinate space has real dimension 2(n+1)>1, hence its path-connected image under projectivization provides connectedness of the projective factors and their Segre image. Holomorphic ratios of homogeneous lifts have complex derivatives on a nonzero coordinate patch. The real projector derivative is used only to establish injectivity of the ratio derivative; complex inverse differentiation then supplies holomorphic chart changes. This does not establish intrinsic de Rham comparison or the divisor-realization step. The degree-zero sorry warning is still unresolved and receives no theorem credit.
