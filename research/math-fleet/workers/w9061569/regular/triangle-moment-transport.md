# G26: triangle-moment constrained interval transport

Continuation of d895cf33 (interval transport), be065a87 (balanced transport), and the earlier W103 rounded-cut attribution. This is a graph-level necessary condition; no unrestricted Ramsey proof is claimed. In particular the historical G16 component classifications are not repeated.

## 1. Exact triangle incidence moment

Let A be original adjacency of a finite simple C4-free graph, L its leave, B=A∘L and C=A-B. Put g=A1, b=B1, c=C1. Each edge of C belongs to precisely one triangle, since two distinct common neighbors would make a C4. Consequently C is the edge-disjoint sum of the adjacency matrices of the triangles. Vertices can occur in multiple triangles. For every q in [0,1]^N put M=c^T q and T_c=1^T c (six times the number of triangles). Then
    q^T C q >= max(0, M-T_c/3, 2M-T_c).
For a triangle with q values a,b,c', twice the pair product is nonnegative and is at least 2(a+b+c')-2 and 4(a+b+c')-6. The first nontrivial assertion follows from
    ab+bc'+c'a-a-b-c'+1 = (1-a)(1-b)(1-c')+abc' >= 0,
and the other from the sum of the three complement pair products. Sum over actual triangles, observing that each vertex occurs c_v/2 times. This works for fractional labels, not just binary cuts; it is an exact rounded moment. It differs from previous single-vertex triangle-partner degree caps, as it constrains arbitrary weighted induced triangle-edge mass, including all three-vertex incidences at once.

There is also a Jensen alternative, when T_c>0:
    q^T C q >= (3M^2/T_c - sum_v c_v q_v^2)/2.
Indeed 2(ab+bc'+c'a)=(a+b+c')^2-(a^2+b^2+c'^2), and Cauchy-Schwarz over T_c/6 triangles gives the bound. If T_c=0 then q^T Cq=0. One can take the maximum with the elementary bounds 0, q^TAq-q^Tb, 2M-T_c, and the previous rounded triangle bounds. For nonnegative fractional q, q^TBq<=q^Tb. For a binary label, 2M-T_c also follows from the ordinary cut capacity. The triangle k=1 bound is stronger than these elementary bounds in the actual finite controls below.

## 2. Exact two-moment transport dual

Use x=B(1-q), y=Cq, h=x+y, r=x-y=b-Aq, p=Aq,
    l=|b-p|, u=g-|b+p-g|,
and S=E h with uniform vertex mean E. As in interval transport, l<=h<=u. Additionally h=b-Aq+2Cq, so
    E(q h) = (q^Tb - q^TAq + 2q^TCq)/N >= R
where R is obtained from any lower bound for q^TCq above. For real z and gamma>=0 define z_v=z+gamma q_v. The exact dual is
    4 W/N >= 2zS+2gamma R-E z_v^2
               +E[(l-z_v)_+^2+(z_v-u)_+^2]-E r^2,
    W=(1-q)^T BCq=x^Ty.
Proof: (h-z_v)^2>=dist(z_v,[l,u])^2 and 4xy=h^2-r^2. Expand and average, using E(h z_v)>=zS+gamma R. Gamma=0 recovers the earlier one-moment bound exactly, not merely a weaker approximation. If a separate upper moment is known, the same argument applies with negative gamma and the upper moment in place of R.

For binary q, this is optimal for the interval relaxation with the additional lower moment constraint. Suppose 0<lambda=E q<1 and the relaxed feasible region is nonempty. Compute the earlier unique unconstrained projection h*=clamp(z,l,u) with prescribed mean S. If E(qh*)>=R, it remains optimal. Otherwise any optimum must have E(qh)=R: interpolate any vector with moment greater than R toward the unconstrained optimum, keeping the mean and interval constraints, and use convexity of squared norm. Now optimize independently in the two binary classes, with total mass R in the q=1 class and S-R in the q=0 class (normalized by N). Clamp at respective centers z1,z0. Their order can be chosen z1>=z>=z0 since class one mass increased and class zero mass decreased. Setting gamma=z1-z0 gives equality in the two-moment dual. Thus the new bound has a computable exact rational optimum for binary labels. This is optimal only for the interval-plus-moment relaxation, not a claim of realizability by an actual graph.

## 3. Fixed Ramsey offsets

Retain all hypotheses and notation of interval-far-transport.md: N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0, eta in {0,1}; g=d+O_j(1), centered A/d converges to the mean projection in normalized L2 uniformly on bounded vectors. Let t=b/d clipped to [0,1], tau=E t, lambda=E q, m=E(tq), S=tau+lambda-2m. Define beta=2j+3/2, alpha=lim E(g-d), K=floor(beta-alpha), a=beta-alpha-K, H=K-alpha, and kappa=lim tr(L^3)/(Nd^2). Work on subsequential limits. With L(t)=|t-lambda| and U(t)=1-|t+lambda-1|, write
    P=max(0,lambda-m-(1-tau)/3,2(lambda-m)-(1-tau),
             lambda^2-m,
             [3(lambda-m)^2/(1-tau)-E((1-t)q^2)]/2).
Omit the last term if tau=1 (then C mass vanishes). This follows by dividing the finite C bounds by Nd and using mixing q^TAq/(Nd)->lambda^2. The lower moment is R=m-lambda^2+2P. For every z,gamma>=0 in the sense z arbitrary, gamma nonnegative, the necessary bound is
    kappa <= H+E(a-t)^2+2(a lambda-m)
       - (1/2) max(0, 2zS+2gamma R-E(z+gamma q)^2
           +E[(L(t)-z-gamma q)_+^2+(z+gamma q-U(t))_+^2]
           -E(t-lambda)^2).
The term E(z+gamma q)^2 here means expectation of the square. Passage of the interval distance and bounded first and second moments follows by the Lipschitz bounds on bounded sets and previous centered mixing. At tau=1 omit the quotient; for tau<1 it is continuous. Optimizing the centers after taking a subsequence is legitimate by applying the finite inequality to each fixed pair of bounded limiting centers. This contains the previous same-label interval bound (gamma=0), applies to irregular graphs and every fixed offset, and does not require a spectral conjugacy family.

## 4. Exact same-label separation

Take three atoms t=7/8,1/8,3/4 of masses 3/4,1/8,1/8, with binary q=0,1,1. Then lambda=1/4, tau=49/64, m=7/64, S=51/64. The old interval optimum is h=(6/7,3/8,6/7). It gives putative C mass 3/56, satisfies the elementary lower mass bound max(0,lambda^2-m,2(lambda-m)-(1-tau)), but fails the triangle lower mass 1/16. The new required moment is R=11/64. The exact optimal projected h'=(5/6,3/8,1) is obtained at z0=5/6,z1=1, gamma=1/6. The difference of averaged squares is 1/336, yielding strict improvement of 1/672 in the cap. At j=0, alpha=0 the previous cap is 1783/1792, the new cap 763/768, and the scalar kappa=497/500 lies strictly between them. This is a scalar separation at this fixed label, not a graph construction, not a claim to pass all earlier inequalities or all earlier optimized labels. In particular it is not an improved universal central-incidence bound.

## 5. Exact actual graph controls and replay

Local Python exact integer and rational audit: 166 genuine C4-free graph controls, 114 irregular, 12056 binary label ledgers (all nontrivial subsets on small graphs), 1826 fractional triangle ledgers, 36168 far-slot cap checks, 50 strict triangle-specific improvements to the two-moment norm optimum over both earlier interval and elementary adjacency-mass bounds, 150 strict cap checks, 2197 pointwise scalar triangle checks. Two final runs byte-identical.

First strict actual control: graph atlas 130, order 6, min degree 2, binary q=(0,0,1,1,0,1) in NetworkX atlas order, K=0. Previous interval and elementary-moment cap 137/4; triangle-moment cap 34; actual sum(T+2h cross correction) is 16. It is a small nearest-band irregular graph, not a large witness. No strict regular mixed-incidence example was found in this particular binary-label audit. Controls overlap previous audits. No synthetic graph is presented as a realization.

Audit file SHA256 b1ce0e05a8ff6b75e69d9871b679e368fdfe80e5eedf9d84f47a9ca6874304ce, JSON SHA256 fa0785608ba0e2bc21651d37be16ea086de38a5c4d08c086a64dca181277bf82. Both local attachments require the previously attached graph-generator helper; no remote audit bytes claimed here.

## 6. Formal scope

TriangleMomentTransport.lean contains six public scalar/finite-sum auxiliary declarations: fractional triangle rounding, its finite sum, the squared triangle sum identity, pointwise interval transport, summed moment-constrained dual and exact separation. The actual graph extraction, Jensen transfer, binary optimality and asymptotic theorem are mathematical proofs, not end-to-end Lean formalizations. The unrestricted infinitely-many-forbidden-orders theorem remains open.
