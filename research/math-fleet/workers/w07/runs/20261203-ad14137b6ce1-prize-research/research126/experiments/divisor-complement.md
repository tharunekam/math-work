# Divisor-complement traces

Let M be a squarefree product of d≥3 distinct primes, let D(M) denote all its positive divisors, and set A(M)={u+M/u:u∈D(M)}. Equal traces give the same unordered root pair of the quadratic X²−aX+M=0. Thus |A(M)|=2^{d−1}=:n. For a finite set X let P(X) be the set of all primes dividing a sum of two distinct elements.

## Exact reduction

For u,v|M, put g=gcd(u,v), x=u/g, y=v/g, and h=M/(gxy). The four factors g,x,y,h are pairwise coprime. Then

    (u+M/u)+(v+M/v) = (g+h)(x+y).

The vertices are distinct precisely when xy>1 and gh>1. Under these conditions x and y are distinct, g and h are distinct, and xy and gh are both nonempty proper subproducts of M. Conversely, for any coprime divisors x,y with 1<xy<M, the vertices at u=x and v=y are distinct, and their sum is (1+M/(xy))(x+y). Consequently

    P(A(M)) = union of the prime divisors of x+y over coprime x,y|M with 1<xy<M.

In particular, for every generator q dividing M,

    P(D(M/q)) ⊆ P(A(M)) ∪ {p:p|M/q},     |D(M/q)|=|A(M)|.

To verify this inclusion, remove the common gcd of any two ordinary divisors of M/q. Its prime factors divide M/q; the remaining coprime numerators have nonempty product dividing M/q and their sum occurs in the display above. Conversely each of the coprime sums in that display is a sum of distinct ordinary divisors of M/q for at least one omitted q. For d≥3 the union of the deletion-cube supports contains every prime p|M, since one can omit a different generator while retaining p and a further generator r and use p+pr. Hence the exact identity is

    ⋃_{q|M prime} P(D(M/q)) = P(A(M)) ∪ {p:p|M}.

Also P(A(M))⊆P(D(M)). Thus any o(n/log n) result from the complement-trace construction transfers to *every* deletion cube D(M/q) at the identical cardinality and cost of at most d−1 additional primes. These additional primes are o(n/log n). Conversely any small-support ordinary divisor cube gives a trace cube of half the cardinality, with no extra supporting primes. Commonality of the two asymptotic questions does not decide either.

For an odd prime p∤M, write B(M,p) for the reductions modulo p of D(M). The prime is absent from P(D(M)) exactly when B(M,p) and −B(M,p) are disjoint. Equivalently no vector ε∈{−1,0,1}^d has ∏q_j^{ε_j}=−1 in the multiplicative group modulo p. For the trace cube absence requires this condition only for words whose support is proper; this is the deletion-cube criterion. If p=2 and M is odd then 2 supports both families directly. Pure collisions at +1 give differences of divisors and do not by themselves supply support.

Taking u=1 and v=q at a smallest prime q|M gives a primitive sum of size at least (M+1)/(q²−1), since gcd(M+1,M/q+q) divides q²−1. This verifies superpolynomial size of a gcd-reduced pair sum, for example along the first d primes, since q=2 and log M/log n→∞. A lower bound on the whole reduced sum gives no corresponding superpolynomial lower bound on an individual prime-power divisor of that sum. The stronger prime-power height condition remains unverified for this family.

## Computation

divisor-complement.py tests four predetermined initial prime lists at each dimension 3 through 10. It constructs every distinct trace, enumerates coprime partial sums by ternary words, certifies the factorization of each positive value, and checks the exact (g+h)(x+y) identity for each unordered pair of trace vertices. For d≤7 it independently factors the actual trace pair sums and compares the full prime union. For d≤6 it also checks the ordinary divisor support by directly factoring its pair sums. The ordinary support for larger d is obtained by including the full-mask coprime sums and the generators, all of which occur in ordinary pair sums.

The complete receipt is divisor-complement.jsonl. Run python -B divisor-complement.py to reproduce it.

| Family | d | Trace vertices | Trace supporting primes | Ordinary divisor supporting primes | Distinct proper coprime sums |
| --- | ---: | ---: | ---: | ---: | ---: |
| first-primes | 6 | 32 | 91 | 110 | 245 |
| first-primes | 8 | 128 | 808 | 887 | 2315 |
| first-primes | 10 | 512 | 7304 | 7608 | 22254 |
| first-odd-primes | 6 | 32 | 100 | 113 | 260 |
| first-odd-primes | 8 | 128 | 897 | 968 | 2470 |
| first-odd-primes | 10 | 512 | 7888 | 8197 | 23619 |
| first-1-mod-4 | 6 | 32 | 176 | 204 | 313 |
| first-1-mod-4 | 8 | 128 | 1599 | 1683 | 3015 |
| first-1-mod-4 | 10 | 512 | 14370 | 14802 | 28156 |
| first-3-mod-4 | 6 | 32 | 136 | 158 | 297 |
| first-3-mod-4 | 8 | 128 | 1217 | 1313 | 2927 |
| first-3-mod-4 | 10 | 512 | 11394 | 11755 | 27725 |

No tested series approached n/log n. The finite tests do not exclude different choices of generators. The reduction above holds for all squarefree inputs.
