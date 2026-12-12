# Positive equilibrium stress and uniform rigidity for separated vacancies

2026-12-12 UTC. Written mathematics; extends SINGLE-VACANCY-KORN.md on the pinned prior handoff 984dd5e82b392196271ed2652eadd3ab73c68ad9. No Lean acceptance is claimed.

## Statements

Let Lambda be the unit triangular lattice, with basis e1,e2 at 60 degrees and e3=e2-e1. The lattice graph metric in integer coordinates is max(|i|,|j|,|i+j|). Let V be a finite vacancy set. On Lambda minus V let u be a finitely supported displacement field with |u|<=M, and suppose the displaced packing is one-separated.

(A) If distinct vacancies have graph distance at least 3, then for a universal M0>0, M<M0 implies u=0, independently of the cardinality and arrangement of V and the support diameter. The exact finite reconstruction certificate in the companion script gives M0=1/85824.

(B) More generally assume V is independent in the nearest-neighbor lattice graph (distance at least 2). Let b be the number of vacancies that have another vacancy at graph distance 2. If M<=1/257472, extend u to V by averaging the six occupied neighbor values. Then, summing over undirected lattice edges,
 
    E(v) = sum |v(q)-v(p)|^2 <= 1152 b M^2.

Moreover the total squared-distance excess on all original occupied nearest-label edges is <=3456 b M^2. The bound is independent of the number of isolated vacancies. This does not hold merely by assuming approximate triangles; the common-phase labels and vacancy separation are hypotheses.

## 1. Exact equilibrium stress without clean-row restrictions

For each occupied nearest-neighbor edge pq define w(pq)=1 plus the number of vacant common nearest neighbors of p and q. Both endpoints of the hexagonal ring around any vacancy are occupied, by independence. Every edge has at most two common nearest neighbors, hence 1<=w<=3, and w<=2 if vacancy distance is at least 3.

At an occupied vertex p the unmodified six lattice directions sum to zero. Removing a vacant neighbor h removes the contribution h-p. The two ring edges around h incident to p have directions summing to h-p: in coordinates relative to h, if p=h+a and its two ring neighbors are h+b,h+c, then b+c=a. Thus adding one to the weight of each ring edge repairs precisely the missing force. Adding these repairs over vacancies gives the exact vector equilibrium

    sum_(q occupied neighbor of p) w(pq)(q-p)=0.

There is no restriction on the number of vacancies and no loss from intersecting ring repairs.

For an oriented nearest edge p->q, write d=q-p, z=u(q)-u(p), s=d dot z. Finite support and equilibrium imply sum_occ w s=0 by collecting coefficients of u(p). The sums are finite since only edges incident to displaced sites can contribute. One-separation gives 2s+|z|^2>=0. Hence

    sum_occ w |s| = 2 sum_occ w max(0,-s) <= sum_occ w |z|^2.
    S_occ = sum_occ s^2 <= 2M sum_occ w |s| <= 2M wmax E(v).

Here E is the full lattice vector-difference energy of the extension v described above. Also the exact stress identity is

    sum_occ w (|d+z|^2-1) = sum_occ w |z|^2 <= wmax E(v).

Because every occupied-edge squared gap is nonnegative and w>=1, the unweighted gap sum is bounded by the same expression. These identities replace the clean-row telescoping argument.

## 2. Uniform missing-edge reconstruction

Let H be the graph ball of radius 2 about 0, with 0 omitted. There are 18 sites. Include every nearest-neighbor edge of H. This framework is infinitesimally rigid: in the sector spanned by e1,e2 the three elementary triangles with vertex triples (e1,e2,e1+e2), (e1,2e1,e1+e2), (e2,2e2,e1+e2) form an edge-connected union. Rotate by multiples of 60 degrees. Adjacent sectors share the two distinct sites at distances 1 and 2 on their common ray. Any infinitesimal rigid motions agreeing there agree everywhere. This covers H. Rigidity of an elementary triangle and propagation over shared edges follow directly from two independent vector projections.

For an isolated vacancy h (no other vacancy within graph distance 2), the translate h+H contains no other vacancy. Extend v(h) as the average of its six neighbors. If the projections on the edges of this patch vanish, all patch velocities are an infinitesimal rigid motion a+omega Jx, and the extension at h is the same rigid motion because the six neighbor positions average to h. Therefore the six missing-edge projections vanish on the kernel of the finite patch projection map.

By finite-dimensional linear algebra, the sum of squares of the six missing projections is bounded by Cpatch times the squared projection sum on the 36 occupied edges of the patch. The companion exact rational certificate represents velocities in basis e1,e2 and doubles projections, selects 33 independent rows A of the 36-row projection matrix, and verifies C A=F for the six missing-edge rows F. Its squared Frobenius norm is 47, so Cpatch=47 is valid by Cauchy-Schwarz. Doubling all projections cancels from the inequality. The constant's existence also follows independently of the computation from the kernel argument.

A specified occupied edge can appear in at most 19 translated radius-2 patches since each center lies in the 19-site ball about its first endpoint. Every missing edge has exactly one vacant endpoint, by independence. Write C0=1+19*47=894. If all vacancies are isolated we obtain S(v)<=C0 S_occ, where S is the full lattice squared projection sum. With b nonisolated vacancies, their six missing projections each have absolute value <=2M since all extended values have norm <=M. Thus

    S(v) <= C0 S_occ + 24 b M^2.

## 3. Full lattice Korn inequality and conclusions

For finite support v, the full lattice inequality E(v)<=24 S(v) follows as in SINGLE-VACANCY-KORN.md. For completeness, Fourier weights for the three axes are |exp(i alpha)-1|^2, |exp(i beta)-1|^2, |exp(i(beta-alpha))-1|^2. Their largest w is at most twice the sum of the other two, so the second largest is >=w/4. The sum of the two corresponding unit-axis projection matrices has least eigenvalue 1/2. Consequently the projected energy integrand is at least w|vhat|^2/8, and the full energy integrand at most 3w|vhat|^2. Integration (finite Fourier polynomials and orthogonality) proves the inequality. The extension has finite support.

For separated vacancies, wmax<=2, b=0. Combining gives E<=24*C0*4M E=85824 M E. For M<1/85824, E=0 and connectivity plus finite support gives v=0. This proves (A), including an empty vacancy set.

For independent vacancies, wmax<=3 and E<=144 C0 M E+576 b M^2. When M<=1/(288 C0)=1/257472, E<=1152 b M^2. The gap identity in Section 1 gives the claimed unweighted gap budget <=3456 b M^2.

## 4. Original cluster consequence and limits

For any finite one-separated original cluster S, assume injective lattice labels J within displacement M<1/85824. Form the full conflict neighborhood N(S)={lambda:dist(lambda,S)<1}. Then J is contained in N(S). Replacing N(S) by S in the full lattice gives exactly the displaced packing above with V=N(S) minus J and finite support. If any displacement is nonzero, (A) implies V contains two distinct sites at graph distance at most 2. In particular the old gain>=2 theorem is strengthened to spatially concentrated vacancies, even if the replacement gain is arbitrarily large. An optimizer application may charge these pairs to distinct interior conflict components via the previous diameter-cover separator theorem, but there is no proof that enough such components exist.

If V is independent and M<=1/257472, any original edge of length <=1.05 has nearest-neighbor labels: distinct labels have separation <=1.05+2M<sqrt(3), and the next lattice distance after 1 is sqrt(3). Hence the sum of squared-length excess of all these edges is <=3456 b M^2. For any sigma>0 there are at most 3456 b M^2/sigma such edges with squared gap >=sigma. This is an original-coordinate statement conditional on common-phase labels and independent vacancies, not a result for arbitrary optimizers. In particular the known nonunit matching has no uniform positive gap lower bound, and the previous growing local charts do not furnish these hypotheses globally. No exact triangle or unrestricted root proof follows yet.

Two adjacent vacancies allow small nonzero motion, as in SINGLE-VACANCY-KORN.md, so vacancy geometry genuinely matters. The present result does not assert that distance 3 is necessary. No native Lean replay of the stress, reconstruction or Fourier argument has been performed.
