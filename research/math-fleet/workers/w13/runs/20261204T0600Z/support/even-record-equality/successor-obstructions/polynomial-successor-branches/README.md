# Polynomial successor obstructions in four nonzero residue-17 branches

Isolated delegated support for Erdős 647. Root UNSOLVED; registered principal remains W49 generation 4. This advances the documented off-sublattice obligation without another density estimate, endpoint scan or primitive-divisor theorem. It is an unconditional actual divisor obstruction for four explicit doubly unbounded families of attaining candidates, not an exclusion of entire residue classes.

## General uniform factorization obstruction

Let A,B,d,b,e,p,j be positive integers with B|A, d odd >=3, d|e, p prime and coprime to B, and

    tau(B)(e+1) = B*b^d+j+2.
    r=B*p^e, k=B*b^d+j, n=r+k.

Then tau(r)=tau(B)(e+1)=k+2 and r+tau(r)=n+2. At the actual successor m=n-j=r+B*b^d (strictly between r and n), write D=A/B, x=p^(e/d), y=b. Assume p>max(b,D,2), A|m and gcd(A,m/A)=1. Then

    m=B*(x^d+y^d), F=x^d+y^d=U*V,
    U=x+y, V=(x^d+y^d)/(x+y).

Since d is odd, U divides F: x=-y modulo U gives x^d+y^d=0 modulo U. Both U,V>D: U>=x>D, and if V<=D then F<=D(x+y)<=2Dx<2x^2<=x^3<=x^d, contradiction. Here x>=p>b, x>=3. D|F, and c=F/D=m/A is >1 since U,V>D>=1. If c were prime, c|UV implies c|U or c|V. In the first case U>=c and V>D, hence UV>cD=F; the second case is symmetric. Thus c is composite, has at least three divisors, and

    tau(m)=tau(A)*tau(c)>=3*tau(A).

Whenever 3*tau(A)>j+2, this yields the actual strict score excess m+tau(m)>n+2, with no conjecture or heuristic. Since p>b, p does not divide m (it divides neither B nor b), so this is genuinely off the cofactor-multiple sublattice. We do not assert that r is an actual strict record, but if it is, the next strict record must occur no later than m<n.

The prior checked Mod17BranchPrime.lean forces A-coprime prime cofactors at these four shifts for a Good wheel endpoint in the corresponding branch. The argument above gives a direct actual divisor violation under explicit arithmetic coprimality, without needing to assume Good(n) or apply the earlier prime theorem as a black box.

## Four explicit seed families and unbounded progression

W=360360, M=17W=6126120. Use the following seeds (j,A,B,d,b0,e0,R), with n%17=j%17:

    (14,238,238,11,2,60929,3539)
    (28,476,14,3,23,42591,4325351)
    (30,510,170,7,2,2723,19441)
    (16,136,4,7,33,56824590641,1894889).

Set L=lcm(M,A^2), tB=tau(B), H=d*tB*L*phi(L), and for every integer h>=0 put

    b=b0+H*h, k=B*b^d+j,
    e=(k+2)/tB-1.

Since H is divisible by tB*d*phi(L), b^d-b0^d is divisible by that same integer (factor the difference of powers). Thus e is an integer, e=e0 mod d and e=e0 mod phi(L). Also k=k0 mod L and e>=e0. For ANY prime p=R mod L with p>max(b,D,13), Euler's theorem gives p^e=R^e0 mod L. Hence n has the same exact residue mod L as the seed. The replays establish gcd(R,L)=1, W|n, n%17=j%17, and, since A^2|L, A|m and gcd(A,m/A)=1. Every prime factor of B divides L, so p is coprime to B. Dirichlet supplies infinitely many such primes for EVERY h; h itself is unrestricted, so both b and the attaining gap can be unbounded. This uses only the classical prime-in-progression theorem. The inequalities in the general proof exclude every such p, not just almost all.

| j | L | n mod L | (m/A) mod A | lower bound for tau(m) | budget |
|---:|---:|---:|---:|---:|---:|
|14|729008280|266666400|181|24|16|
|28|1458016560|1121440320|243|36|30|
|30|520720200|445404960|223|48|32|
|16|833152320|540179640|29|24|18|

## Exact all-shift local admissibility for specified moduli

For each row, every paired test of the form 2*tau(gcd(n-s,L))<=s+2 passes for all positive s<n, and the same holds for M. Proof: gcd only depends on n mod L, and its divisor count is <=tau(L). It therefore suffices to check s=1,...,2*tau(L), exhaustively done by both replays; all later inequalities are automatic. The four L have 1728,2160,1728,2016 tested shifts respectively; each M has 768. All four gaps k0 exceed both test caps. Thus any s>k (earlier than r) passes these tests strictly. This is a precise finite-modulus boundary: **all paired tests for the named L pass, yet the actual successor at the branch's forced-prime shift fails**. No claim is made for arbitrary enlarged moduli, for actual earlier strictness, or that all other true budgets pass. The constructions are not full candidate witnesses.

Exact seed prime parameters (complete trial division): 3539,4325351,19441,5000808809. The last is R+6L. The explicit seed moduli permit exact modular evaluation without constructing gigantic integers. Python and independent JavaScript validate the complete residues, primalities, 16 sampled period identities, all 10,704 paired shift checks, and exact lower/budget comparisons. The universal periodicity and factorization proofs above are algebraic, not inferred from the sampled identities.

## Verification and remaining scope

The Lean source is an uncompiled arithmetic bridge: it covers the exact prime-quotient contradiction, coprime divisor lower bound, score excess and the three positive-polynomial identities. It does not formalize the complete parametric construction, primality certificates or Dirichlet. The archived verified Mod17BranchPrime.lean is prior work; no credit or new kernel check is claimed for it. Lean/lake/elan absent and direct git DNS lookup failed. The existing CI 47457197309 succeeded on an older source and is not evidence for this packet. No independently callable theorem-review subagent was available. Python/JS replay agreement is not independent formal review. Authenticated site access unavailable (originating browser context missing); public exact root is open, and W49 remains the registered principal. No claim acquisition/release, main STATE/registry changes, workflow edits or upstream submissions.

This advances actual successor coverage in four of the five nonzero surviving mod-17 branches, but only for the displayed polynomial families. Residue 0, residue 15, generic prime cofactors, unrelated exponents and possible exceptional actual strict records remain unresolved. Next: seek factorization identities at forced-prime shifts for those remaining classes, or actual whole-tail proof; compile these and the accumulated support drafts in the pinned environment. Do not repeat the low-range search or promote this to the exact root.
