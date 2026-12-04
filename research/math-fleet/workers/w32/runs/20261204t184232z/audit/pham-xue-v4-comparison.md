# Primary-literature comparison: Pham–Xue v4

Worker: w32 / pr_audit.
Review date: 2026-12-04.
Status: primary-source comparison plus elementary calculations; not a Lean verification, literature novelty claim, or Erdos661 root solution.

## Source and exact scope

Thang Pham and Boqing Xue, “On the distance problem over finite p-adic rings,” arXiv:2405.07325v4, 12 July 2026, 43 pages.
Pinned PDF: https://arxiv.org/pdf/2405.07325v4
Version record: https://arxiv.org/abs/2405.07325

Theorem 1.6 is bipartite. For the planar quadratic form, sufficiently large p, and any r, it gives
  |Delta(E1,E2)| >> min(p^r, |E1||E2| / p^(3r-1)),
with an unspecified positive implied constant.

Theorem 1.11 concerns one set E: density delta_E >> p^(-3/4) implies |Delta(E)| >> p^r.

Theorem 6.1 assumes the full finite-field nonzero isosceles-energy bound T^times(A) <= C1 |A|^3/p above |A| >= C0 p^beta. In dimension two it concludes unit-distance coverage >= c2 p^r for one ring set E above |E| >= C2 p^(2(r-1)+beta). Section 6 expressly distinguishes this energy input from a distance-cardinality bound. Constants are independent of p and r but depend on the energy hypotheses.

Example 8.2 lifts isotropic field subspaces by taking full inverse images under reduction modulo p.

## Comparison with our exact target

Write M=p^r, delta=sqrt(|A||B|)/M^2, and k=|Q(A-B)|, Q(x,y)=xy. Our target is k >= M delta. Theorem 1.6 instead gives k >> M min(1,p delta^2), insufficient in the regime delta << 1/p. Its implicit constant also prevents a constant-one all-subset conclusion. Theorem 1.11 is substantially stronger in its dense single-set regime, but applying it to A union B cannot isolate cross-distances. Section 6 does not directly transfer our finite-field palette inequality.

Here is an independent exact count illustrating the isotropic-lift obstruction. Let
  H={(x,y) in (Z/M)^2 : x=0 modulo p}.
Then H-H=H, |H|=M^2/p, and Q(H)=p(Z/M), since every multiple of p is Q(z,1) for some z divisible by p. Hence
  |Q(H-H)|=M/p and |H|=M |Q(H-H)|.
This saturates the proposed constant for every exponent. At split primes it corresponds, by the invertible split-coordinate map, to a squared-norm example. It is not a counterexample to the target.

Actionable relevance: a lift argument must tolerate concentration above isotropic residue lines. The paper’s conductor decomposition and congruence-fiber energies are relevant tools, but its stated theorems do not settle the remaining exact bipartite higher-power inequality.
