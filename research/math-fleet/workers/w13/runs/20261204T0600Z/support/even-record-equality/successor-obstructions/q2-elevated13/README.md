# Elevated-13 degree-six branch: exact local limit and unconditional successor failures

Isolated W13 successor-obstructions support. Reservation 56277060c9c2b3b00abaaaf61a3e04f7a6937165. No root solution, owner transfer or upstream submission. All new claims below are ordinary mathematics with exact independent arithmetic replays; the Lean file is an uncompiled draft.

## Scope and exact wheel

Let ell>13 be prime, B=5460*13^ell, r=2*B^(ell-1), n=r+2*ell^6-2. This is the remaining elevated-13 form from q2-distinguished. The exact factorization of r is 2^(2ell-1)*3^(ell-1)*5^(ell-1)*7^(ell-1)*13^(ell^2-1), so tau(r)=2ell^6 exactly and r+tau(r)=n+2. Prior classification (also follows by checking wheel prime powers) gives W|n for W=360360 iff ell=9 mod10, ell=2 or 9 mod11, ell^6=1 mod13. Since ell is odd, ell^6=1 mod8 and 16|r, so 2W|n. These congruences exclude ell=17,19,31; ell is at least 23, enough for all size inequalities below. The only goal in this note is the actual endpoint shift property Good(n): tau(n-j)<=j+2 for every 0<j<n.

## New modulo-19 successor classification

For primes p not dividing 5460*13, the residue of n mod p is F_p(t,a)=(2*(5460*13^t)^(t-1)+2*a^6-2) mod p, with t=ell mod(p-1), a=ell mod p, using Fermat's theorem. For p=19, t is in {1,5,7,11,13,17}; a is nonzero. The exact finite images by t are:
- 1: {2,3,14}
- 5,11,17: {3,10,11}
- 7: {3,4,15}
- 13: {7,14,15}.

For each residue j in {2,3,4,10}, j|W and 19|n-j imply 19j|n-j, and twice tau(19j)>j+2. The paired-divisor argument applies because (19j)^2<n-j: for a|x and a^2<x, the divisors of a and their multiples by x/a are disjoint divisor sets, giving tau(x)>=2tau(a). Thus every Good endpoint in this form has n mod19 in {7,11,14,15}.

In EACH remaining residue branch Good forces an actual coprime prime cofactor:
| n mod19 | shift j | factor a=19j | budget j+2 | 2tau(a) |
| 7 | 7 | 133 | 9 | 8 |
| 11 | 30 | 570 | 32 | 32 |
| 14 | 14 | 266 | 16 | 16 |
| 15 | 15 | 285 | 17 | 16 |

In all four rows a divides n-j. If any prime dividing a also divided (n-j)/a, the paired bound on a*p would exceed j+2 (a is squarefree; twice tau(a*p)=3tau(a)). If the coprime quotient were composite, its at least three divisors would again exceed the budget by multiplicativity. The quotient is >1 by size. Therefore n-j=aP, P prime coprime to a. The shifts 14 and 30 are exact predecessor ties (tau(n-j)=j+2 by lower and upper bounds). In particular residues (n mod17,n mod19)=(13,11),(14,14),(15,15) are impossible: the corresponding shift contains a further prime 17 and the same pairing gives strict excess. Other joint failures are covered by the exhaustive table below.

## Exact local limit for this fixed form

Set M0=3603600=lcm(2W,25), M=M0*17*19*31=36082846800. For every wheel-compatible unit ell mod M, n mod M is determined by (n mod25,n mod17,n mod19,n mod31), since 2W|n. For mod25, n=2ell^6-2 mod25; for other three factors use F_p. All p-1 divide M0. There are 17280 admissible units mod M0, partitioned into 240 groups by (ell mod16,ell mod18,ell mod30,n mod25). For each group, independent nonzero residues modulo 17,19,31 give image multiplicities by direct exact finite modular powering. CRT gives 149299200 wheel-compatible unit classes mod M distributed over exactly 3740 endpoint cells. The paired test 2tau(gcd(n-j,M))<=j+2 depends only on the endpoint cell. Since tau(M)=2880, every j>=5758 passes; test 1..5757, stopping at the first failure. All failing shifts in the table are at most 45. Actual n-j>M^2 follows from r>=2*5460^6, and all these j are after r since j<2ell^6-2. Thus each rejected cell gives an actual strict score excess at a successor. Exactly 139 cells, corresponding to 5603904 parameter classes (3.7534722222%), pass all paired shifts for this M. The complete weighted table and first failure counts are in python.json. This does not assert a Good endpoint.

## Every one of the 139 locally surviving cells contains infinitely many actual failures

This is stronger than exhibiting one surviving cell with a hidden failure. For each of the 139 cells, seeds.json gives [A,M*p,p,j], with gcd(A,M*p)=1 and a prime p not dividing M, p-1|M0, and F_p(A mod(p-1),A mod p)=j mod p. The shift j is the modulo-19 prime-cofactor row from above. The extra primes used are 37,41,53,71,79,101,241. Both replays verify all modular roots, primality by trial division, CRT, and coprimality of each seed. For every prime ell congruent to A mod M*p, all wheel and cell residues persist, and p divides n-j as well as a=19j. The paired bound on ap gives tau(n-j)>=2tau(ap)=4tau(a)>j+2; n-j>(ap)^2 follows already from n-j>M^2. Dirichlet gives infinitely many prime ell in each such coprime progression. Hence every surviving endpoint cell has infinitely many actual non-witnesses which the entire fixed-modulus test cannot detect. This is an exact local limitation, not a claim that every parameter class has such a progression or that all members of all cells fail. If r is an actual strict record then any indicated strict score excess occurs after r and the next strict record is at most n-j.

The extra-prime distribution of the 139 seed progressions is 14 for 37, 76 for 41, 30 for 53, 8 for 71, 6 for 79, 2 for 101 and 3 for 241. Example first row: ell=551916581449 mod1479396718800, p=41, j=7, cell (0,0,7,0). This illustrates the all-cell theorem, not a finite endpoint scan.

## Verification and residual gap

Python 3.13.5 direct enumeration of units and divisor-product table; independent V8 JavaScript enumeration factors off the independent prime 7 and computes tau by trial factorization. Full classification and seed JSON bytes agree via exact archived data and matching FNV-1a checks; source/output SHA-256 and Git blob IDs are bound in receipts/readback. The new Lean draft copies the previously verified Mod17 prime-cofactor packing lemmas and states the finite mod19 image, conditional four-branch prime cofactor theorem, exact ties and strict-score bridge. The Fermat/exponent reduction, weighted cell counts and Dirichlet progressions are still ordinary mathematical proofs, not kernel-checked. Local lake is absent (exit 127); git upstream DNS resolution fails; current upstream Lean/Mathlib pins not independently refreshed. Previous canonical guard CI 47282635380 is successful, not a check of this file. Owner-scoped verification is required. Remaining: the free-prime form, exceptional parameter classes with actual prime cofactors, higher degrees and general attaining indices. No exact root proof or official checker acceptance.
