# Strongly regular leaves at half-integral Ramsey bands

Status: mathematical proof, with arithmetic auxiliary checker requested separately. Not the canonical root. Continuation of G23 under the same designated label. The checkpoint d243fae58df51ab57714571cb9d41dc49d57ccb8 already handles near-bipartite cuts; this is a distinct connected-leave restriction.

**Theorem.** For fixed j >= 0, eta in {0,1}, let d be a positive integer, a=4j+3, N=(d+j)^2+floor((d+j)/2)+eta. If d >= 2000 a^6, no simple C4-free graph of minimum degree d on N vertices has a strongly regular leave (constant number lambda of common leave neighbors on adjacent pairs, constant mu on nonadjacent pairs). This includes disconnected strongly regular leaves. The bound is deliberately conservative.

Proof. First remove the regularity assumption.

Let g=A1 be the degree vector, D its maximum, ell=L1 the leave degree vector, k0=N-1-d(d-1), and k the uniform leave degree. The C4-free two-walk identity gives A^2=diag(g)-I+J-L and Ag=g+(N-1)1-ell. Thus k<=k0 and D(d-1)<=N-1. Let q=mean(g), x=g-q1. If the leave is regular, then Ax=(1-q)x+constant*1, so x^T Ax=(1-q)||x||^2. Cauchy-Schwarz implies ||Ax||^2 >= (q-1)^2||x||^2. On 1-perp, the Gram identity gives ||Ax||^2 <=(D-1+k)||x||^2, since ||L||<=k. Consequently if (d-1)^2>D-1+k, x=0 and G is regular. At the claimed threshold, k<=k0<ad, D<=d+2a (from D(d-1)<=N-1=d(d-1)+k0), and (d-1)^2>(a+1)d+2a-1. So G is regular and k=k0. This argument covers irregular original witnesses with regular leaves, not just strongly regular leaves.

More generally put y=ell-mean(ell)1 and let P be orthogonal projection onto 1-perp. The exact identity is y+(q-1)x=-PAx, giving ||y+(q-1)x||^2 <=(D-1+max ell)||x||^2 and ||y|| >= (q-1-sqrt(D-1+max ell))||x||. These are finite graph-level variance constraints. In the near-square band, any nonzero original-degree variance forces corresponding leave-degree variation on scale d^2 in the variance ratio.

Now let L be the leave adjacency and A the original adjacency. The exact identity A^2=(d-1)I+J-L implies L is k-regular with k=N-1-d(d-1). Set epsilon=(d+j) mod 2 and c=2j^2+j-epsilon+2eta-2. Then 2k=ad+c, |c|<=a^2, k>=d and k<ad, N>2k+1 (all using d>=2000a^6 and a>=3). On 1-perp, L has all eigenvalues <=d-1.

The strongly regular parameter equation, counting edges from the neighbors of a fixed vertex to its nonneighbors, is
  k(k-lambda-1)=mu(N-k-1)=mu d(d-1).
If mu=0, all connected components of L are cliques of order k+1. There are at least two, and their constant contrast gives eigenvalue k>d-1, impossible. Hence mu>0 and L is connected. For large d, k>mu by the bounds below.

On 1-perp the two roots r,s of X^2-(lambda-mu)X-(k-mu) are the only possible eigenvalues. They have opposite signs and both occur (otherwise L is scalar on 1-perp, incompatible with both edges and nonedges). The discriminant is a positive integer. If its square root is irrational, the two roots have equal multiplicities by rationality of the characteristic polynomial (or trace), so 2k+(N-1)(lambda-mu)=0, impossible since 0<2k<N-1. Thus r and s are integers (rational algebraic integers, or discriminant parity). Put s=-m. Then r=(k-mu)/m and lambda=mu+r-m. Substitution gives
  mu*d*(d-1)*m=(m-1)*k*(k-mu+m).
Since mu>0 and d>1, m cannot be 1; m>=2.

Bounds: mu <= k(k-1)/(d(d-1)) < (a^2+3)/4, since k <= a(d+a)/2 and
  a^2(d+a)^2 < (a^2+3)d(d-1)
for d>=2000a^6 (expand and use (2a^3+a^2+3)d+a^4<3d^2). Since a odd and mu integral, mu <= (a^2-1)/4. Then k^2-mu*d^2 >= d^2/4 - a^3*d/2 >= d^2/8, by k=(ad+c)/2. The parameter identity gives
  r >= lambda-mu = (k^2-mu*d(d-1))/k -1-mu
    >= d/(8a)-1-mu >= d/(16a).
The last inequality uses d>=16a(1+mu). Thus 2<=m=(k-mu)/r<=16a^2. All these estimates hold for the displayed threshold.

Multiply the substituted identity by 4 and insert 2k=ad+c. The result is E*d^2+F*d+H=0, where
 E=4mu*m-(m-1)*a^2,
 F=-4mu*m-2(m-1)*a*(c-mu+m),
 H=-(m-1)*c*(c-2mu+2m).
We have |F| <= 64a^4+576a^5 <=640a^5 and |H|<=560a^6, hence |F|+|H|<d. Reduction modulo d forces H=0. Divide by d and reduce modulo d again: F=0; then E=0. Adding E and F yields -(m-1)*a*(a+2(c-mu+m))=0. The first two factors are nonzero and the third odd, contradiction. QED.

The obstruction comes from the exact coefficient of d, not merely the leading-order SRG parameter relation. It works even if the SRG eigenvalue multiplicities themselves are large; no packing or twins assumed. It excludes this family at every sufficiently large order of every fixed offset band, not arbitrary graphs. The uniform-leave regularity implication removes the original regularity hypothesis. Mixed original degrees with nonuniform leave degrees remain unresolved.

## Exact independent local computation
Source erdos552_srg_affine_audit.py SHA256 f701ea23fe458388f85b1c04ca34bcb23788fe0874ce6dc65cf7a0d285509695; result erdos552_srg_affine_audit.json SHA256 8b8f47628fd355d516d791f0c3ed34e5a635901f196256075617c375093048c0. Local attachments; not yet archived here. Two executions byte-identical. NetworkX atlas plus C5, Petersen and Hoffman-Singleton controls: 8 regular C4-free graph instances, 6 with SRG leaves, 2 genuine positive integral connected SRG controls satisfying N>2k+1 (Petersen: (N,d,k,lambda,mu,m)=(10,3,3,0,1,2); Hoffman-Singleton: (50,7,7,0,1,3)). C5 is the boundary N=2k+1. Finite scan j=0..8, d=2..500, eta=0,1: 8793 orders with N>2k+1, 1062129 mu tests, 7689 parameter identity candidates, 13 integral PSD/multiplicity survivors. These survivors are arithmetic profiles, not asserted graph realizations. 2424 large coefficient sample checks at conservative threshold, j=0..100. The theorem uses a proof, not extrapolation from finite scan.

## Verification boundary
Four arithmetic lemmas in regular/SRGAffineObstruction.lean. The graph extraction, variance argument, eigenvalue argument and coefficient bounds above are not yet end-to-end Lean formalized. Do not report checker acceptance until the actual run and receipt are observed. No root filing.
