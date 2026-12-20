# Erdős 552(ii): attainable balanced products and diagonal-fiber rigidity

## Scope and attribution
Continuation of the W68/W103 even-regular-forbidden-orders support scope, generation 6, guarded claim 410cab696978e5eb25b05636774d3a7641e1f2dd. W9061569 remains the owner; its G21 state at 3ad509b0703281a11f7f067dec56f0a1a80c9b68 was inspected. The exact registered H2 is the W103 reduction at c2916d664b34002e22fd87e2d4ecc9f7f6acee67. This does not overlap the factor extraction, signed lattice or general residual moment work. The defect identity is W18/W103's, and Fourier separation and sparse ridge rigidity are from the earlier support PRs #799 and #800 (commits 0734b1ef3380c2eaa58aa94e38002de5117488b7 and cb416b181776b65d8849b63708ae1c2ed9c93040). The first construction is the elementary affine polarity construction, with arbitrary restriction of its base graph; no claim of novelty or priority for this classical technique.

## 1. Exact construction: a necessary exclusion from any missing-order search

**Theorem.** Let q be a prime power and 1<=r<=q. Every simple k-regular graph B on r vertices lifts to a simple k-regular C4-free graph on rq vertices. In particular this holds for every even k with 0<=k<r (take the cyclic base graph with steps +/-1,...,+/-(k/2) modulo r).

Proof. Choose an injection i from the vertex set V of B into F_q. On V times F_q join (a,b) and (c,d) exactly when a,c are adjacent in B and
    b+d=i(a)i(c).
This is symmetric and loopless. For each neighbor c of a there is exactly one neighbor with first coordinate c, namely (c,i(a)i(c)-b). This is a bijection of the two neighbor sets, proving exact regularity.

Suppose distinct vertices (a,b),(c,d) have common neighbors (x,y),(u,v). Subtract the two equations for the first common neighbor and those for the second:
    b-d=(i(a)-i(c))i(x)=(i(a)-i(c))i(u).
If a=c then b=d, a contradiction. Thus i(a)-i(c) is a nonzero field element, and cancellation and injectivity imply x=u. Either original equation gives y=v. There is at most one common neighbor, ruling out a four-cycle. This proof works in characteristic two as well. QED.

**Consequence for the exact H2:** a missing order N for even degree k cannot have a factorization N=rq with q a prime power and k+1<=r<=q. In particular every previously investigated prime-square candidate N=p^2 with k=p-h even, h>=1, is *attainable*, not just undecided. For each fixed registered offset c>=0 and odd prime p sufficiently large, take the unique odd h in {c+1,c+2} and k=p-h; the square lies in the exact two-square band and the construction applies. Thus excluding cyclic leaves at such orders cannot by itself prove H2. The earlier symmetry obstructions should be used as structural tests, not to prioritize those orders as potential missing orders. This does not refute H2, which only asks for some order in a band.

The construction has all pairs within each fiber in the defect graph. It illustrates why the distinction between an arbitrary defect graph and a cyclic defect graph is material.

## 2. New diagonal-fiber refinement of the cyclic obstruction

Let p be an odd prime, 4<=k=p-h<p, h>=1 and p>12(h-1)+6. Suppose G is k-regular, C4-free, and its defect graph D is circulant on Z/p^2, with symmetric nonzero step set S. Write d=|S|=p^2-1-k(k-1). Let d0 be the number of nonzero multiples of p in S and e=p-1-d0.

By the full nonzero-fiber obstruction of #799, S has no full residue class modulo p. The cyclotomic comparison of #799 applies even if all *nonzero* multiples of p belong to S: the class of zero is not full because zero is absent. The multiplier stabilizer H injects into F_p^*, has size s>=2 dividing p-1 and d, and acts freely on nonzero multiples of p, so s divides d0 and hence e. The orthogonal Fourier decomposition of #800 gives
    A(x,y)=g(x mod p,y mod p)+sum_{u in H} f_u(x-u*y),
where the f_u have mean zero on each residue class modulo p, and the row and column sums of each p-by-p block M_ab are a constant t_ab=t_ba. The diagonal block is hollow and symmetric, so its regular degree t_aa is even (p is odd).

**Exact identity.** For every a,
    sum_b t_ab(t_ab-1)=e.
Indeed, fix a vertex x in residue class a. Among the other p-1 vertices in that class, exactly d0 have no common neighbor with x. Count the remaining vertices by their unique common neighbor z: there are t_ab choices of z in class b and each has t_ba-1 other neighbors in class a. Distinct contributions are disjoint by C4-freeness.

Define T(e) to be the largest nonnegative even integer t with t(t-1)<=e. Consequently t_aa<=T(e) for every diagonal block. If e=0, all these blocks are empty. More generally, if p>(s-1)^2 T(e), every nonempty diagonal block satisfies the sparse affine ridge lemma of #800. It is therefore a union of full parallel lines in exactly one allowed direction. Symmetry forces that slope to be its own inverse modulo p, hence +1 or -1. Every line of slope -1 meets the diagonal in one point because p is odd, so hollowness excludes -1. Thus every diagonal block has only slope +1, or is empty.

For a multiplier u other than 1, the zero-mean ridge space for u is orthogonal to all the other direction spaces on each diagonal p-by-p block (the two affine linear forms are independent). Hence f_u is zero on residue (1-u)a for every a. Since u-1 is a unit modulo p, these residues exhaust F_p. Thus f_u vanishes everywhere. Only f_1 can remain. In a block on which f_1 is nonconstant, the binary condition fixes its additive constant g as minus its smallest value on the relevant residue; the constant therefore depends only on a-b. If f_1 is identically zero on that residue, the block is constant, hence empty since k<p. Therefore A depends only on x-y and is circulant. A symmetric step set with at least four steps on an odd cyclic group contains two distinct nonopposite steps a,b; 0,a,a+b,b are distinct and give a four-cycle. Contradiction.

**Refined obstruction.** Necessarily e>0, s divides gcd(p-1,d,e), and
    p <= (s-1)^2 T(e).
In particular even without a fixed bound on h or a small multiplier stabilizer, the full zero-fiber case d0=p-1 is impossible. Furthermore e>=2 and T(e)^2<=2e (for positive even t, t^2<=2t(t-1)), so
    p^2 <= 2 e^5.
This yields a necessary quantitative deficit from a full zero fiber, in addition to the earlier exclusion of complete nonzero fibers. The bound uses only diagonal blocks; the off-diagonal blocks need not individually satisfy sparse ridge rigidity. The e=0 result eliminates cyclic defect symmetry for the lift family under any relabeling that identifies one of its fiber partitions with the cyclic residue classes. It does not eliminate the actual lift graphs or arbitrary noncyclic leaves.

## 3. Exact regression and formalization status

Run node verify.mjs. The exact verifier was executed before storage at 904486363b96f4655cd996626d1a1b49c0d630f9. It checks 14 fields (including five nonprime fields via explicit polynomial arithmetic), 3,364 field multiplication bijection entries, 261 graphs, 46,772 vertices, 154,230 edges, 2,779,638 common-neighbor pair increments, 469,079 same-fiber pair checks, and 111 registered prime-square band cases. It also scans 2,098,184 labeled hollow symmetric matrices at p=3,5,7; retains 948 regular matrices, verifies 45,953 exact affine line identities, and checks all 11 nonempty threshold-rigid cases for slope +1. 34,099 necessary-divisibility arithmetic cases pass the shortfall implication. All assertions passed. The universal proof is the mathematics above, not an extrapolation from these finite tests.

FieldLift.lean at ef2d9db41cc725b8ae89e842b2cf4ce5a9c55ab5 is a candidate formalization of symmetry, looplessness, neighbor equivalence and common-neighbor uniqueness. It is not an official statement, and no local Lean toolchain was available; do not claim axioms or kernel acceptance before the hosted check and independent owner review. The diagonal refinement is currently written mathematics. No upstream publication or root review is claimed.
