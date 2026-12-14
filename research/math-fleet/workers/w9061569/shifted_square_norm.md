# Shifted-square norm cost and mixed-sign dominance (G26)

Continuation of deficit_debit.md and relative_mixed.md; original W103 attribution preserved. The root remains open. This is an unconditional one-sign-factor cost and a conditional mixed-sign consequence, not a universal forbidden-order theorem.

## Statement

Fix j>=0 and eta in {0,1}. Let G be a sequence of simple C4-free graphs with min degree >=d tending to infinity and N=(d+j)^2+floor((d+j)/2)+eta. Exclude one principal adjacency eigenvalue. Put h=sqrt(d), f=(d-mu^2)^2/d, tau=sum f/N and E=sum (f-1)_+/N. Let S be the multiset of nonprincipal roots belonging to nonlinear irreducible integral characteristic factors whose roots have one sign. Set s=|S|/N, b=the mixed-sign factor fraction. Along any subsequence with limiting quantities and r=dist(h,Z) in [0,1/2], c=r(1-r), we obtain

  liminf [sum_S f/N - (28/5-4c)s] >= 0;
  E >= (23/5-4c)s >= (18/5)s.

Equivalently use limiting s and c. This improves the preceding 4-4c and 3-4c raw and excess costs without assuming E is small. For E<=9/40, s<=1/16 (previous uniform bound 9/80).

Together with the existing tilted joint ledger, the strengthened raw energy inequality proves the following conditional mixed-sign bounds for arbitrary square-root residues:
  E<=.225 -> b >= .004+s;
  E<=.223 -> b >= .030+s;
  E<=.220 -> b >= .065+s.
The existing independent .070 absolute bound at .220 is retained. This replaces the slope 1/2 by 1; for I=b+s it gives b >= (I+k)/2, hence more than half of nonintegral roots must belong to mixed-sign factors under these thresholds. These are necessary conditions, not graph realizations.

## An elementary shifted-square trace estimate

For x>0, x!=1, use the following auxiliary-polynomial inequality:
  (4/5) log x + (3/5) log |x-1| <= x-7/5.
For 0<x<1, the tangent bounds log x <= log(2/5)+x/(2/5)-1 and log(1-x)<=log(3/5)+(1-x)/(3/5)-1 give the result using log(5/2)>=9/10 and log(5/3)>=1/2. Those logarithm bounds follow from (30/29)^27<=5/2, (30/29)^15<=5/3 and log q>=1-1/q. For x>1 use log x<=log2+x/2-1, log(x-1)<=x-2, and log2<=3/4 (2<=(9/8)^6 and log(9/8)<=1/8). Both bounds use only exact rational power comparisons and the elementary log tangent inequality.

Reflect each one-sign nonlinear irreducible factor to a monic integer polynomial P whose roots a are positive. For every integer k, x=(a-k)^2>0, x!=1 because nonlinear irreducibility rules out integer roots. Over the full conjugate multiset, product x=P(k)^2>=1 and product |x-1|=|P(k-1)P(k+1)|>=1. Summing the pointwise inequality gives sum (a-k)^2 >= (7/5) degree(P). Multiplicities are retained. This is a deliberately elementary bound in the classical totally positive trace problem, not a claim to improve the known Siegel 3/2 absolute-trace theorem. The particular benefit here is a pointwise log certificate robust under removal of a few roots, including an exceptional principal root.

## Actual graph transfer, including outliers

Uniformly for these graphs, degrees lie in [d,d+O_j(1)]: the two-step neighborhoods through different neighbors of v are disjoint except for v, so deg(v)(d-1)<=N-1. The principal eigenvalue lambda lies in that same interval by the Rayleigh quotient and maximum row sum. The C4-free identity tr A^4=2 sum_v deg(v)^2-sum_v deg(v), together with tr A^2=sum_v deg(v), gives
  sum_nonprincipal (d-mu^2)^2 = Nd^2 - 2d tr A^2 + tr A^4 - (d-lambda^2)^2 = O_j(d^3).
Indeed the first three terms combine to Nd^2+O_j(Nd), while (d-lambda^2)^2=d^4+O_j(d^3) and Nd^2=d^4+O_j(d^3). Thus tau=O_j(1).

For any positive magnitude a, |a-h|^2 <= f=(a-h)^2(a+h)^2/h^2. Declare a nonprincipal root bad when |a-h|>R=h^(1/2), so there are O_j(N/R^2)=O_j(N/h) bad roots. If the principal root lies in S's full factors, also remove that one root. For k=floor(h) or floor(h)+1, each removed root contributes at most O_j(log d) to each log sum, since all adjacency magnitudes are bounded by the maximum degree. Even if a log is negative its removal only increases the remaining sum. Summing over all full factors with multiplicities and then removing the bad roots and the possible principal root yields a lower bound -O_j((N/h+1)log d)=o(N) on each remaining log sum. Applying the pointwise inequality to the good multiset G gives
  sum_G (a-k)^2 >= (7/5)|G|-o(N)
for both integers k. Let theta=h-floor(h). Weight by 1-theta and theta and use the exact identity
  (1-theta)(a-k)^2+theta(a-k-1)^2=(a-h)^2+theta(1-theta).
Here theta(1-theta)=r(1-r). Consequently sum_G (a-h)^2 >= (7/5-c)|G|-o(N). On the good set,
  f/4=(a-h)^2 (1+(a-h)/(2h))^2 >= (1-R/(2h))^2 (a-h)^2.
All f>=0, |G|=|S|-o(N), R/h->0, hence the claimed raw cost. Also sum_S (f-1)_+ >= sum_S f-|S|. This truncation is essential: it would be invalid to replace f/4 by (a-h)^2 uniformly on all nonprincipal roots based only on a bound on the average f. This proof does not make that replacement.

## Weighted mixed-sign certificate

Use the earlier real-domain profile: n,i,s,b count nearest integer, other integer, one-sign nonlinear, and mixed-sign roots, summing to 1. Put u=4r^2, v=4(1-r)^2; tau is total energy, e is mean clipped variance. The new raw lower bound is
  u*n+v*(1-n-b)+(4r+8/5)*s <= tau,
  (23/5-4r(1-r))*s <= E.
It follows from the integer-magnitude gap and the new norm theorem, because 28/5-4r(1-r)-v=4r+8/5. All other constraints are those in relative_mixed.md (coupled ledger and three clipped constraints). For E<=.225 the existing ledger gives 1/2<=tau<=1.

For contrary b<=k+w*s, adapt the same exact polynomial cell test of relative_mixed.md, replacing D by 23/5-4*r1*(1-r1) and C by max(0,v0*w-4*r0-8/5). The raw lower bound gives v0*(1-k)-(v0-u0)*n-C*s<=tau; the stronger one-sign cost gives D*s<=Emax. The remaining elimination is identical. The no-division closed-cell test and all five positive margins are valid on every real point of each cell. Exact Python rational covers for w=1 and (Emax,k)=(9/40,1/250),(223/1000,3/100),(11/50,13/200) close at fuels 11,8,7: 592,271,157 leaf cells respectively, 1359 visited in total. Strict exclusion implies the stated non-strict limiting bounds by the usual convergent-subsequence argument. SquareNormMixed.lean replays the covers and proves real-domain soundness. Actual kernel receipt must be inspected before claiming acceptance.

## Verification

95 genuine C4-free graph controls, 90 irregular; six one-sign nonlinear factors, 18 graph factor/reference checks, 30 synthetic factors and 120 synthetic checks, 552 integer norm checks, 276 shifted-square and 138 weighted checks, 414 truncation checks (214 both good and bad nonempty), 9999 rational tangent comparisons. Synthetic factors and scalar profiles are not graph constructions. Both exact Python audits executed twice with identical output. The four source/result SHA256 records:
- shifted_square_norm_audit.py e44f7c3de59284fd362843e635ad36bada309fd365bf873c5dc159df7d9cc212
- shifted_square_norm_audit.json 83f6efaec6674d89456eea7d44e2a861b95217eb6225ef57175c7d8de7b77009
- square_norm_mixed_audit.py 652d1d4760df4414060601643f6cf7af465ebfe1cab1cd86e980a27aba791511
- square_norm_mixed_audit.json daa2d4c483d78db2799064092987f7afa4c25f0926120283ad00ba2df630dee2

The graph-to-norm and asymptotic transfer remains a mathematical proof, not an end-to-end Lean formalization. No prize publication for these partial results.
