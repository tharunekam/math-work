# The fixed-conjugate nine-site family has no fourteen-site extension in the one-rare board

Let a nineteen-site planar set have at most nine distances and at most one distance realized by at most nineteen unordered pairs. Suppose that a fourteen-site subset has at most eight distances and contains the nine-site equality word `011023323214456120203330206544415614`.

The established ten-site seven-distance exclusion forces every additional site to use the same eighth length. The seven-circle cutoff in the fourteen-site subset bounds every equal-spoke multiplicity by six. The complete eight-variable observer search is archived in `six-nine-moving/family-13367/0.json` through `7.json`. These eight disjoint first-spoke ranges produce 473 finite spectra, 816 field grades, and six residual generic profiles.

## Generic profiles

The exhaustive recognition in `nine-dihedral-recognition.md` identifies the core as the equilateral triangle \(\{1,\zeta,\zeta^2\}\), where \(\zeta=e^{2\pi i/3}\), and the six points \(z\zeta^j,\overline z\zeta^j\), where \(\operatorname{Im}z=\pm\sqrt3/2\). Write \(x=\operatorname{Re}z\). The color-preserving order-three rotation and reflection, together with uniqueness from the three marked central distances, make this geometric description exhaustive. The recognition proof is pinned to `85388d3999dde85ac691bbeb08503382d9c51419`.

On the positive-height chart, the only realizable residual profiles are `000333707`, `033007073`, and `370070330`. Their positions are

\[
(1/2-x)\{1,\zeta,\zeta^2\}.
\]

Every one introduces the same squared length \(4x^2-2x+1\). Their mutual squared distances are the old value \(3(x-1/2)^2\). The other three profiles fail the old-spoke equations for every parameter. On the negative-height chart the two profile triples exchange roles and the same three geometric sites remain.

The independent polynomial checker `nine-saturated-fixed-conjugate-generic.cjs` uses \(t=2x\), coordinates multiplied by four, and the integer metric \(3\Delta X^2+\Delta U^2\). It verifies all thirty-six core distances and all fifty-four candidate spokes on each orientation. For every invalid profile, two residuals are \(48(t-1)\) and \(96t\). Twice the first minus the second is the nonzero constant \(-96\), excluding every real or complex parameter. Each valid profile determines a unique point from the central distance differences. Consequently the generic branch supplies at most three sites, while five are required.

## Finite spectra

Every finite field grade either has fewer than fourteen possible sites or receives a further final-order test. Exactly four recorded grades reach the search threshold of fourteen. All four have maximum final order eighteen under the nine-distance cap. They therefore cannot lie in the assumed nineteen-site set.

The full finite audit and the exact generic checks are in `nine-saturated-fixed-conjugate-fourteen.json`, pinned with the executable at `8b6bb330454389db41c746e0b671c7a1a6d3d356`. The observer source is pinned to `8cf84d3681848b4eee8175a86ef5a9c34e44e013`. The finite-prime argument keeps the eight labels distinct and nonzero, so any actual compatible completion retains distinct sites after reduction. The final-order test additionally verifies the radical generators and spoke coincidences exactly before enumerating nineteen-site candidates.

This excludes the displayed nine-site core from the fourteen-site subset under the stated ambient assumptions. These calculations ran in V8. Native Lean integration and the root theorem remain pending.
