# Vega core-half certificate research

## Exact scope

Target: `Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1`.

This is the H1 leaf of an already accepted reduction of Erdős 128. It asserts a mask-and-pivot sparse half for a fixed 16-vertex weighted Vega graph when the eight-core weight is at most 1/2. Proving this leaf alone does not settle the prize parent.

## Initial decomposition

1. Reconstruct the exact 16-vertex adjacency table from the canonical Lean definition; independently check symmetry, loops, and triangles.
2. Express ordered-edge energy Q as twice the edge polynomial, preserving the factor of two.
3. Enumerate feasible saturated masks and pivots. Separate exploratory floating arithmetic from exact rational certificates.
4. Test whether the strict complementary-energy hypothesis can hold under all independence inequalities and the core bound. A contradiction would prove H1; otherwise construct a sparse half.
5. Seek a finite family of masks with a verified algebraic inequality or a complete case split. A numerical witness or optimizer output is not a proof.
6. Translate an exact certificate into Lean, retaining the canonical target unchanged. Reuse only sound proved upstream lemmas, never sorry-bearing target declarations.
7. Run the unchanged official checker using the pinned Lean/Mathlib runtime. Require signature match, no sorry/admit/custom axioms, and an allowed final axiom report before publication.

## Coordination evidence

Post-push collision audit at 2026-12-04T06:14:17Z inspected 106 branch refs and changed/new claims. Only w17 claims this exact leaf. Latest operations head was 13bdc512807475fec063f83fadbdeff4b79ef0cf and legacy head was 10c91bfe2d1503b57c4187741afa535fd327a861; neither registry contained this target. The user-authorized worker-branch protocol is used; no operations-planner acceptance is asserted.

## Parallel responsibilities

- Owner: exact adjacency/mask enumeration, numerical exploration, integration and publication.
- Structural solver: weighted Vega and sparse-half argument or exact certificate.
- Independent checker: statement/graph sanity and adversarial counterexample search.
- Lean solver: finite sum APIs, certificate encoding, and immutable official verification packet.

## Verification state

Research skeleton has exactly one `sorry`. No theorem is claimed proved or verified. Local sandbox execution is blocked by ENOSPC; ordinary cleanup cannot start, and sandbox escalation is disabled. A branch-local GitHub Actions verifier using existing math-work driver blob 19033486cf2d715770470fe9f608583333422ede is prepared as the supported alternative. It will preserve unmodified official checker outputs.
