# Exact differential spectrum by affine intersections (W104 continuation)
Ordinary result, not Lean-certified. This supplements the existing ANTIPODAL-CUBICS.md classification and the two-q-plus-three exact spectrum: it does not claim a new family exclusion or replace those arguments.

Let Q=2^m, K=GF(Q), L=GF(Q^2), 0<=j<m, s=2^j, t=2^(m-j), d=1+s(Q+1). Write x=az+u with z+z^Q=1 and n0=z^(Q+1), so z^2+z=n0, Tr(n0)=1. Norm N(x)=a^2 n0+au+u^2; N(x+1)=N(x)+a+1. The derivative is
D(x)=a(a+1)^s z+(a^2 n0+a+1)^s+(a+1)^s u+(u^2+au)^s.
Taking t-th powers of both coefficients (a bijection of K^2), the output is (R(a), c_a+M_a(u)), where
R(a)=a^t(a+1), c_a=a^2 n0+a+1, M_a(u)=u^2+au+(a+1)u^t.
Let k_a=|ker M_a|>=2, A_a=c_a+im M_a. For G_r={a:R(a)=r}, the exact multiplicity at (r,v) is N_r(v)=sum_{a in G_r} k_a 1_{A_a}(v).

For S subset G_r let I(S)=|intersection_{a in S} A_a|, I(empty)=Q. The histogram generating polynomial for group r is
H_r(Z)=sum_{S subset G_r} I(S) product_{a in S}(Z^{k_a}-1).
This follows by expanding Z^{N_r(v)} as a product and summing over v. Sum over r, including empty groups, to obtain the full derivative spectrum. Each I(S) is zero if the stacked affine annihilator equations are inconsistent and otherwise 2^(m-rank). This holds even for nonunit d.

If gcd(j,m)=1, each nonzero trace group has at most three elements. Raising R(a)=r to s and writing w=a+1 identifies roots with fixed points of w -> 1+r^s/w^s on P^1(K); the nonzero case excludes 0,infinity. If two fixed points exist, conjugate them to 0,infinity, making the semilinear map w -> c w^s. Its remaining fixed points satisfy w^(s-1)=1/c, with exactly one solution since gcd(s-1,Q-1)=1. The zero trace group has size two. Thus at most eight intersections per trace group and Q binary matrices suffice, giving O(Q poly(m)) exact spectrum computation rather than Q^2 ambient enumeration. For noncoprime j the formula still holds but the subset loop need not be polynomial.

In the coprime case, DU<=4 iff every k_a<=4, every pair with combined weight >4 has disjoint affine images, and every triple intersection is empty. In particular three weight-two hyperplanes with independent normals intersect; a weight-four affine space and weight-two hyperplane can be disjoint only if the latter normal lies in the former annihilator and their constants disagree. These rank witnesses are suitable for formalization.

For arbitrary j, g=gcd(j,m), the exact kernel mass is sum_a(k_a-2)=Q-2^g. Indeed for u outside {0,1}, M_a(u)=0 iff a(u+u^t)=u^2+u^t. In the fixed subfield GF(2^g) the left side vanishes and the right side is nonzero; outside it there is exactly one a. Count pairs (a,u). If all k_a<=4, exactly (Q-2^g)/2 classes have weight four.

The original independent replay compared 54 complete ambient histograms at half-degrees 2 through 10. The base-field-only calculation excluded all nonzero j at m=11,13 and both coprime-j unit candidates at m=12. This is a restricted-family spectrum method, not a new ambient count. No upstream formal claim.
