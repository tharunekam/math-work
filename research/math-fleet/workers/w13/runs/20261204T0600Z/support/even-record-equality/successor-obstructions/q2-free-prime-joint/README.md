# Joint 17/19/31 obstruction and uniform smooth-exponent exclusion

Isolated W13 delegated support, not a root proof. Reservation a00c7149e48b4cb61c7c5316dc27de820bafc9b4. Registered W49 generation 4 is preserved; its recorded operations lease is expired, and authenticated site ownership has not been established. W13 principal state is not modified.

## 1. Joint local test, with actual successor certificates

Use the prior degree-six q=2 classification. Let p,ell>13 be distinct primes, neither equal to 17,19,31, r=2(5460p)^(ell-1), n=r+2ell^6-2, and 360360|n. Since r is divisible by 16 and ell^6=1 mod8, 720720|n. The exact earlier wheel conditions force ell=9 mod10, ell^6=1 mod13, and the mod11 pair in {2,9}x{5,6} or {3,8}x{1,10}. Hence ell>=29 and t=ell mod720 has 48 possibilities, exactly t=19 or29 mod30. The restrictions here explicitly omit p=17, which is not resolved by the unit enumeration.

Put W'=720720, M=W'*17*19*31=7216569360. Let c=(n mod17,n mod19,n mod31). At any positive shift j,

    D(c,j)=gcd(W',j)*product(q in {17,19,31} with j=c_q mod q).

This is exactly gcd(n-j,M), because the three new primes are distinct and coprime to W'. There are tau(M)=1920 divisors, so all paired inequalities 2tau(D)<=j+2 are automatic for j>=3838; the finite table checks j=1,...,3837. For every failed test, D^2<n-j: indeed D<=M and n>=r>2*(5460*17)^28, far exceeding M^2+3837. Also j<2ell^6-2. The previously kernel-checked divisor_pair_lower gives tau(n-j)>=2tau(D)>j+2, an actual strict successor excess. Thus Good endpoints cannot occupy any failed cell. If r is an actual strict record, the next one occurs at or before that n-j.

The single-prime allowed residue sets are A17={0,11,13,14,15}, A19={0,7,11,13,14,15,17}, A31={0,7,11,13,14,15,17,19,21,22,23,25,26,27,28,29,30}. The joint test reduces 595 cells in their Cartesian product to 404. The additional 191 fail first at j in {7,11,13,14,15,26,28,30,32,45,48,90}. See the complete counts in stdout.

Write a_q=ell mod q and b_q=p mod q. Fermat's theorem gives c_q=(2*(5460b_q)^((t-1) mod(q-1))+2*a_q^6-2) mod q. All a_q,b_q are units under these hypotheses. Each of the 48 t choices has (16*18*30)^2 ordered residue pairs. The replays count exactly 213166080 pairs passing the three separate tests, but 118990080 passing their joint test. Of the 271872 (t,b17,b19,b31) classes with at least one separate-test-compatible a triple, 8832 have no joint survivor. In particular the following entire class is excluded for EVERY ell and p in it:

    ell=29 mod720; p=1 mod17, p=3 mod19, p=13 mod31.

Indeed separate passing would force c17 in {14,15}, c19=15, c31=17. If c17=14, shift 48 has 25296=48*17*31 as a divisor and 2tau(25296)=80>50. If c17=15, shift 15 has 4845=15*17*19 as a divisor and 2tau(4845)=32>17. These two explicit obstructions require no assumption about primality of an unknown cofactor. The same counts show no additional p-triple is eliminated uniformly over all t by this particular joint sieve: 6912 p-triples survive with some t, exactly as for the separate tests.

Exact limitation: each joint surviving parameter residue pair is attained by infinitely many actual prime pairs. Choose p in its given three reduced classes and p=5 mod11, then ell in its given three classes, ell=t mod720, ell=2 mod11, ell=1 mod13. CRT gives reduced classes; Dirichlet gives infinitely many primes and the wheel conditions hold. Thus none of these residue pairs can be rejected by the named test alone. This is not a claim of actual Good endpoints.

## 2. New actual coprime prime cofactors

For a divisor D of n-j, the previously verified prime_cofactor_of_margins theorem forces (n-j)/D prime and coprime to D if j+2<3tau(D), and for every prime q|D, (Dq)^2<n-j and j+2<2tau(Dq). The same elementary divisor proof applies to all three new rows below. The size condition follows from the bound on r (D<=M and q<=31). Each row has at least two of the new primes, and is not implied by the separate one-prime margin tests alone.

| Endpoint cell condition | j | D | 2tau(D) | Budget |
|---|---:|---:|---:|---:|
| (0,17,17) | 17 | 10013 | 16 | 19 |
| c19=14,c31=21 | 52 | 30628 | 48 | 54 |
| (14,17,26) | 150 | 300390 | 128 | 152 |

The second condition occurs in four surviving cells. Thus six distinct surviving cells have new prime-cofactor obligations. The exact enumeration of all such margin certificates with >=2 added primes is finite since j+2<3tau(D)<=5760; the replays agree on precisely these three rows. This does not assert the resulting cofactors are prime, only that Good forces them to be prime.

## 3. Uniform actual failure across every base with sufficiently smooth exponent

This extends the earlier odd-base common-exponent and fixed square-half predecessor route to the even base B and multiplier 2 in the q=2 distinguished-prime family. For ANY even B>=4, odd prime ell, positive degree d, let e=ell-1=2^v u (u odd), r=2 B^e, n=r+2ell^d-2, assuming tau(r)=2ell^d. The actual numbers at offset 2 are r-2=2(B^e-1) and r+2=2(B^e+1). By Bang-Zsigmondy, B^h-1 has a primitive prime for every h|e: h=1 since B-1>1, h=2 since B+1 is odd and >1, and the exceptional base 2 is absent. These primes are all odd, distinct and divide B^e-1. Thus tau(r-2)>=2^(tau(e)+1). For each h|u take a primitive prime for B^(2^(v+1)h)-1, of order 2^(v+1)h modulo that prime. Then B^e=-1 mod that prime (the quotient u/h is odd). These tau(u) primes are distinct and odd, so tau(r+2)>=2^(tau(u)+1). In particular

    2^tau(e)>ell^d+1   => actual predecessor failure;
    2^tau(u)>ell^d-1   => actual successor failure (ell^d>2).

The successor is at r+2<n, and its score is strictly larger than n+2. This is uniform in B, including both free-prime and elevated-13 patterns at degree six. The conditions are sufficient, not necessary. Source for classical primitive divisor theorem: https://mathworld.wolfram.com/ZsigmondyTheorem.html .

For EVERY surviving degree-six parameter residue pair in Section 1, append ell=1 modulo the product Q_h of the first h primes outside 2*3*5*11*13*17*19*31, while keeping the CRT conditions above. Linnik's theorem yields a prime ell_h<=C(K Q_h)^L with fixed K=720*11*13*17*19*31. As ell_h>=Q_h+1, these primes tend to infinity. By elementary prime distribution bounds (or PNT), log Q_h=O(h log h), whereas tau(u)>=2^h. Hence 2^tau(u)>ell_h^6+1 eventually, and both actual offset-2 scores exceed the endpoint budget for EVERY prime p in the specified residue class, distinct from ell_h. The same argument applies to any fixed d and any even base meeting attainment. This uses unconditional Linnik, not a prime-tuple conjecture. Reference: https://teorth.github.io/optimizationproblems/constants/65a.html . Thus each local survivor contains infinitely many excluded exponent parameters, but exceptional parameters outside the smooth-exponent criterion remain open.

Exact explicit example, independent of the Linnik bound: ell=1080319476566039639939309, Q=390063617794393=23*29*37*41*43*47*53*59*61. Q^2>ell, Q|(ell-1), 2^(ell-1)=1 mod ell, gcd(2^((ell-1)/q)-1,ell)=1 for every q|Q. For every prime divisor s of ell the order of 2 modulo s must be divisible by each q (the congruences and gcd tests force it), hence Q|s-1 and s>sqrt(ell). This proves ell prime, without relying on probabilistic primality. Its odd-part divisor count is >=512 and ell^6+1<2^512. The exact wheel-compatible prime p=43 gives endpoint cell (11,13,25), which passes every paired shift for M. In fact every prime p=43 mod(11*17*19*31) gives the same passing cell and wheel. For ALL those p, the preceding primitive-divisor argument proves true failures at r-2 and r+2. These are not whole-root candidates.

## Verification scope

Independent Python 3.13.5 and Node 22.16.0 implementations agree byte for byte, using divisor enumeration versus factorization and direct p-triple projection versus endpoint-cell weighted counting. They also independently check the Pocklington order certificate and local example. New ordinary proofs use the previously checked packing and cofactor theorem, standard primitive divisors and Linnik. The Lean draft contains finite residue certificate, actual shift packing, three coprime-prime rows, and elementary score transfer only; no formalization of Bang-Zsigmondy or Linnik. Local lake is absent; no source is claimed newly kernel-checked. No independent subagent execution, no root proof, no official verdict, no upstream submission. Next: formalize accumulated support with the pinned verifier, eliminate exceptional exponents and control general attaining indices; do not repeat finite endpoint searches.
