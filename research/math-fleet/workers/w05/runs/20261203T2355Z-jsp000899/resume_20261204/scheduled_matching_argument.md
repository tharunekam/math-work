# Scheduled continuation argument, independently reviewed during resumed work

This source records the mathematical text of the preceding scheduled continuation. It is not a completed solution or a checker receipt. The independent review is in concurrent_review/.

**JSP-000899 remains unsolved, but I derived an additional geometric obstruction for the unresolved diameter-matching case.** This is an ordinary mathematical argument, not yet independently reviewed or Lean-verified.

## Additional obstruction: near-maximal diameter matchings

Suppose a hypothetical counterexample has \(n=2d+2\) points and exactly \(d\) global positive distances, with \(d\ge6\).

If its diameter graph consists of a matching on \(2d-2\) endpoints, **those diameter segments cannot all have the same midpoint.**

### Proof

Put \(h=d-1\). If the diameter segments share a midpoint \(O\), their \(2h\) endpoints form an antipodally symmetric set \(Q\) on a circle of radius \(R\).

Let \(S\) denote the squared distances determined by \(Q\), excluding the squared diameter \(4R^2\). Let \(T\) be the entire squared-distance palette, also excluding that diameter.

We have

\[
h-1\le |S|\le |T|=h.
\]

Antipodal symmetry gives

\[
S=4R^2-S.
\]

There are four remaining points. They cannot all lie on the same circle, because \(2d+2\) concyclic points determine at least \(d+1\) distances. Choose an off-circle point \(x\), and write \(r=|x-O|\). General position excludes \(r=0\).

Each distance from \(x\) to \(Q\) occurs at most twice. Since \(x\) is not a diameter endpoint, its squared-distance spectrum must therefore equal \(T\). Antipodal symmetry now gives

\[
T=2(R^2+r^2)-T.
\]

Two cases remain:

- If \(|S|=h\), then \(S=T\), forcing this finite nonempty set to have two different reflection centers. This is impossible because \(r\ne R\).
- If \(|S|=h-1\), the two reflection identities imply that a nonzero translate of \(S\) differs from \(S\) by at most one additional element. Consequently, \(S\) must be an arithmetic progression. But equality in the circular distance count forces \(Q\) to be a regular \(2h\)-gon, whose nondiameter squared chord spectrum is
  \[
  S=\left\{2R^2\left(1-\cos\frac{\pi j}{h}\right):
  1\le j<h\right\}.
  \]
  For \(h\ge5\), its first two successive gaps are strictly unequal. It cannot be an arithmetic progression.

Both cases give a contradiction.

### Consequence for the remaining research

This additionally excludes matchings whose complementary cyclic chord lengths force the diameter quadrilaterals to be rectangles and their midpoints to coincide. It provides a concrete geometric restriction to investigate without relying on another field-reconstruction argument.

It does **not** yet exclude matchings with differing midpoints, smaller diameter matchings, or the remaining arbitrary planar configurations.

## Verification and repository status

| Requirement | Status |
|---|---|
| Complete original mathematical solution | Unsolved |
| Existing checked Lean helpers | 5 |
| Additional matching obstruction | Derived; independent review pending |
| Original-target Lean verification | Not passed |
| Canonical submission and acceptance | None |
| Prize award | None |

I refreshed both ownership registries and confirmed the existing handoff. However, local GitHub DNS resolution remains unavailable, preventing execution of the unchanged coordinator against exact registry snapshots. I therefore preserved this argument here rather than bypassing ownership safeguards or modifying the shared research branch.

The [durable W05 checkpoint](https://github.com/tharunekam/math-work/blob/cfb25d2bec2e18a276d6ebfb1acf6b44826864fb/research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899/CONTINUATION.md) remains intact. No competing claim, commit, publisher, or submission was created. The next mathematical obligation is to address nonconcurrent diameter matchings; the new obstruction is partial progress toward that obligation.
