# Unbounded odd-prime attaining gaps: exact all-shift local admissibility

Isolated support for the existing Erdős 647 claim; root UNSOLVED. This is a new family of gaps not covered by the dyadic-gap construction. The principal W49 operations entry is generation 4, unchanged; the W13 branch is used only for the delegated successor-obstruction research. No ownership transition, site release or upstream submission.

## Theorem
For every odd prime q>=5, put a=(q-1)/2, k=2q, d=2q^a. For every positive finite test modulus L there are infinitely many primes p distinct from 2,q such that n=d*p+k is divisible by W=360360, r=n-k has tau(r)=k+2, and for ALL positive j<n:
    2 tau(gcd(n-j,L)) <= j+2,
with the stronger bound <=j whenever j>k. Nevertheless these n can all be chosen to have an actual predecessor with score >n+2 at j=k+1. In particular the family realizes unbounded nondyadic attaining gaps, not a fixed finite table, and defeats every fixed-modulus paired-divisor/earlier-tie test despite failing actual strictness.

Here tau is the positive divisor count. This does not show r is a strict record or n is Good; it proves the precise limitation of the local abstraction.

## Uniform arithmetic profile
For j>=1 define
    D_j = (j/q^v_q(j)) * q^v_q(j+d-k).
The argument j+d-k is positive. At j=k, D_k=d, hence 2 tau(D_k)=4(a+1)=k+2. We prove
    2 tau(D_j)<=j+2 for every positive j,
    2 tau(D_j)<=j for every j>k.
If q does not divide j then D_j=j. If j=q*u and u is not 2 mod q, then v_q(j+d-k)=1<=v_q(j) and D_j divides j. In either case use 2 tau(j)<=j for j>=7, and the directly checked bound <=j+2 for j=1,...,6. For odd j>=7 all proper divisors are <=j/3; for even j>=8 they are <=j/2 and j/2-1 is not a divisor (otherwise it divides 2).

The remaining case has j=q*u, u=2 mod q. At u=2 we already checked equality. Otherwise u>=q+2 and gcd(u,q)=1. Set h=v_q(u-2+2q^(a-1))>=1, so tau(D_j)=(h+2)tau(u).
If h<a-1, then u-2 is a positive multiple of q^h. If h>=a-1, then u-2 is a positive multiple of q^(a-1), so
    q^h <= u-2+2q^(a-1) <= 3(u-2).
Thus in all cases u>=q^h/3+2. For h=1, 16(h+2)^2=144<=q^2(q+2)<=q^2*u. For h>=2, the elementary inequality
    48(h+2)^2 <= q^2(q^h+6)
holds: at q=5,h=2 it is 768<=775; for larger q the RHS increases, and at each increment of h the RHS at least doubles because (q-2)q^h>=6, whereas the LHS increases by a factor at most 25/16. Therefore 16(h+2)^2<=q^2*u. Pairing divisors gives tau(u)<=2 sqrt(u), and consequently
    2 tau(D_j)<=4(h+2)sqrt(u)<=q*u=j.
This finishes the all-shift proof, including arbitrary high q-adic valuations.

## CRT, genuine prime attainment, and genuine predecessor failure
Enlarge L to M divisible by L,W and q^(a+1), and write M=q^E U with gcd(U,q)=1 and E>a; U is even. Require
    n = k-d mod q^E, n = 0 mod U.
These conditions on n=d*p+k are exactly the reduced prime residue conditions
    p = -1 mod q^(E-a),
    p = -q^(1-a) mod U/2,
where the inverse is taken modulo U/2. The moduli are coprime, and both residues are units. Thus Dirichlet's theorem supplies infinitely many genuine primes p in the resulting reduced class. For large p, p is distinct from 2,q. Since W|M and W has q-adic exponent at most one (q>=5), both congruences give W|n. Exact attainment follows from tau(2q^a p)=4(a+1)=k+2.

For every positive j, gcd(n-j,M) divides D_j: its q-adic exponent is at most v_q(j+d-k), even if that valuation reaches E; all other prime powers divide j. Monotonicity under positive divisibility and the uniform profile give both asserted bounds for gcd(n-j,L).

To force genuine failure, choose s distinct primes ell_i outside M and with 2^s>k+3. Add p=d^(-1) mod ell_i. These residues are reduced and compatible with the earlier conditions. Dirichlet again supplies infinitely many actual primes p. All ell_i divide r-1=n-(k+1)>0, so tau(r-1)>=2^s>k+3. Hence f(r-1)>n+2=f(r). This is a true predecessor excess, not an estimate of the smooth part or a density result.

## Actual finite prefixes: conditional exact limit only
For a fixed J>=k, choose M as above but include all primes <=J, with their exponents exceeding the corresponding valuations of every j<=J (for q use the valuations of j+d-k). Then each D_j divides M and n-j has exactly those valuations at primes dividing M. The CRT progression for p gives a progression n=n0+M*z. All J integer linear forms F_j=(n0+M*z-j)/D_j are nonzero modulo every prime dividing M; any other prime exceeds J, and at most J residues are forbidden because each form has invertible leading coefficient modulo it. This is joint admissibility. At j=k the cofactor is p itself. Under Dickson's conjecture, infinitely many simultaneous prime values would give tau(n-j)=2 tau(D_j) through this fixed J (take the primes large enough to be coprime to D_j). This is a conditional finite-prefix result only, not an all-shift proof or a complete witness. The unconditional theorem above does not use Dickson.

## Checks and remaining obligation
Two independently implemented exact replays check the profile for every q prime between 5 and 101 and every j from 1 to 10000 (240000 profile checks each), the power inequality through h=200, and an explicit actual non-witness at q=5, p=200845103659, n=10042255182960. Python constructs p in the CRT class and proves primality by complete trial division; JavaScript independently checks primality, residues, predecessor divisibility and gcd budgets. Four actual distinct primes 19,23,29,31 divide r-1, giving tau(r-1)>=16>13. The samples are checks, not the justification for the universal proof. No low-range endpoint scan was repeated.

The Lean draft is an arithmetic bridge for the squared budget, not a verified formalization of the profile, valuation argument or Dirichlet. Lean/lake/elan are absent and local git DNS fails. The scoped CI only triggers outside the delegated support path, so no CI or principal STATE file was changed. The public site still lists the root open; authenticated browser access is unavailable. No independent subagent tool is available. Actual exceptional parameters, full strict-record coverage and a verified root remain open. Do not submit any helper as a root proof.
