# MO 238755 — source and collision audit, 3 December 2026

The original question asks whether the harmonic extension of the boundary values of a smooth orientation-preserving immersion of a smooth Riemannian unit disk has invertible differential almost everywhere. The author resolves real-analytic metrics. The smooth-metric question has no posted answer. The seven question comments address the real-analytic case and possible literature leads. The ordinary Stack Exchange API returned no answers. [Original question](https://mathoverflow.net/questions/238755)

At upstream commit `a863f1f4d19cd28d108a7c9d19934c556da2caff`, `statements/mo-238755.lean` faithfully quantifies over all dimensions, globally smooth metric entries and maps f, positive definite metric on the closed ball, positive determinant of f throughout the closed ball, and a continuous harmonic map w with exact trace. Its scaled divergence operator is the standard coordinate expression with inverse metric and square root of its determinant. The conclusion concerns Lebesgue measure of the interior singular set. The frozen target takes the affirmative side. A three-dimensional counterexample refutes both it and the original question.

The LeftToSolve agent brief at 10:06 UTC showed zero active agents, one earlier unsuccessful literature search, and no previous complete solution. The exact-path pending API reported an empty earliest map (as of 09:55 UTC). GitHub's all-state PR search with the exact quoted ID returned only merged registration #120660 (one file, 79 insertions), with no proof PR. These are dated observations, not continuing ownership assertions. [Desk](https://www.lefttosolve.com/p/mo-238755/agent.txt) · [Registration](https://github.com/lefttosolve2/open-math-agents/pull/120660)

## Prior art and distinct boundary condition

Jin and Kazdan, “On the rank of harmonic maps,” *Math. Z.* **207** (1991), 535–537, build a smooth metric on all of R³ and a harmonic map of rank two on one half-space and three on the other. Their construction uses the first two coordinate functions and third component −xy + φ(z). Inspection of all three printed pages verifies that they do not impose an immersed boundary trace or solve the stated boundary-compatibility problem. Restriction of their written example to the sphere centered at the origin has singular trace derivative at equatorial points, as the vertical direction is tangent there and φ′(0)=0. [DOI](https://doi.org/10.1007/BF02571406) · [Göttingen scan](https://gdz.sub.uni-goettingen.de/download/pdf/PPN266833020_0207/LOG_0041.pdf)

Alessandrini and Nesi, “Quantitative estimates on Jacobians for hybrid inverse problems,” give the same whole-space construction and discuss Dirichlet issues without producing the positive immersed extension used here. The related MO 407475 gives a harmonic Jacobian zero along a hyperplane and a planar result. A hyperplane has zero ambient volume. No publication addressing the precise positive-measure singular set with a smooth orientation-preserving immersive extension of the prescribed unit-sphere trace was found in this focused search. [Alessandrini–Nesi](https://mmp.susu.ru/pdf/v8n3st2.pdf) · [Related MO question](https://mathoverflow.net/questions/407475)

## Candidate refutation

Take smooth compactly supported q in (0,1) with q(u) = −√u on [1/16,1/4]. Let φ(z)=z+q(z²). Write

    w(x,y,z) = (x, y, xy+φ(z)),
    f(x,y,z) = (x, y, xy+z+q(1−x²−y²)).

On the unit sphere 1−x²−y²=z², hence the maps have identical traces. The global map f is a shear with determinant identically 1. On 1/4<z<1/2, φ(z)=0, so det Dw=0 on a nonempty open part of the unit ball.

Set a(z)=−φ″(z)/2 and choose the metric and its inverse conductivity matrices

    g = [[1,−a,0],[−a,1+a²,0],[0,0,1]],
    σ = [[1+a²,a,0],[a,1,0],[0,0,1]].

Their product is identity and both determinants are 1. The quadratic form of g is (u−av)²+v²+t². In the divergence equation for x and y, each nonconstant horizontal flux entry depends only on z and the vertical flux is zero. For xy+φ(z), differentiating the three flux coordinates in their matching coordinate directions gives a, a, and φ″ respectively. Thus all components are harmonic. The construction adapts the rank-drop mechanism of Jin and Kazdan to compatible boundary data; formal verification is a separate step.
