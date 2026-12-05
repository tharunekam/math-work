# Two wide coordinates, many thin coordinates, and growing positive defects

**New paper theorem.** Fix positive integers a,b and a finite set S of d≥2 distinct primes. Write N=bφ(m)=am+k=∏_{q∈S}q^{n_q}, with each n_q≥1, k a positive integer, and M=max n_q. Designate two exponent coordinates as wide (any two); put B*=∏ of the remaining d−2 positive exponents, with empty product 1. For fixed nonnegative γ,κ satisfying

    κ + 14γ/9 < 1/3,

the actual raw weight series

    ∑ 1/[k log²(2N/k)]

over all actual (m,k) satisfying B*≤M^γ and 1≤k≤exp(M^κ) converges. The designation can depend on (m,k), since there are only finitely many choices. For polynomially growing k≤A M^D, any γ<3/14 suffices. No squarefreeness or number-of-factors restriction is imposed. This is a positive-defect result, not a statement for both signs or the full derivative. For d=3,k=1 the sharper homogeneous quotient argument in the preceding note gives a larger thin exponent range; this general result trades that extra gain for arbitrary fixed rank and nonconstant right sides.

## Uniform per-defect estimate

Fix a dyadic block J≤M<2J. For each thin coordinate take an upper integer C_i≥1, and put B=∏ C_i. Assume B≤J^(3/2). For uniformity of the prefix estimates below restrict to B≤A0 J^γ with γ<3/14, and k≤exp((2J)^κ) with κ<1/3; these include the stated theorem. For each prescribed k and fixed thin exponent tuple within the given bounds, the number of actual solutions in the block is

    O_{a,b,S}(J^(5/3) B^(5/9) log^(d−1)(2J)).             (1)

The sufficiently-large-J threshold may depend on the fixed cutoffs. The estimate is uniform in k and the thin tuple.

**Real prefix.** Since k>0, ρ(m)=φ(m)/m>a/b. For D0=∏_{p|m, log p≤Y}p, where the product is over distinct primes even when m is not squarefree, ρ(D0)≥ρ(m)>a/b and bφ(D0)−aD0 is a positive integer. Therefore

    1/(bD0) ≤ ρ(D0)−a/b
      ≤ k/(bm) + (log m/log 2)e^(−Y).

Here the ratio depends only on the distinct prime factors, and 1−∏(1−1/p)≤∑1/p. Set Y=J^(2/3) B^(−1/9). Since S is fixed and M≥J, log N≍_S J; uniformly k≤exp((2J)^κ) implies m=(N−k)/a≍_a N and k/m≤e^(−cJ) for some fixed c>0 and large J. Thus log D0≥Y−O(log J). Delete p in S, p=2, and p|k. The lost logarithmic mass is O_S(1)+log k=O_S(1+J^κ)=o(Y), since Y≥c J^(2/3−γ/9) and κ<1/3. Retained prefix mass is at least Y/3. This deletion is necessary for a nonzero congruence; treating all p|k as if the target were a unit would be invalid.

**Candidates and congruences.** Every p|m has p−1|φ(m), so all prime factors of p−1 are in S and its thin valuations are at most the C_i. In a shell K≤log p<2K, K dyadic, the broad valuations are O_S(K), and the thin valuations have at most ∏(C_i+1)≤2^(d−2)B choices. The log mass W(K) of candidate primes is O_S(B K³). No primality distribution theorem is used.

Let A1,A2 be the two broad prime bases, and H2=|<A1,A2>| mod p, a divisor of p−1. For fixed thin tuple and k, each true p-incidence satisfies

    A1^v A2^w ≡ k (∏_{thin} q_i^{n_i})^(-1) (mod p).

The right side is a unit after the prefix deletions. Its solutions lie in at most one coset of the index-H2 kernel lattice. In the broad exponent square of side O(J), the packing bound is O_S((J/K)²) for K≤Y≤J, by the cleared-difference separation. The full-dimensional bound is O(J²/H2) by the triangulation/index argument. In deficient dimension, using λ_p the shortest nonzero sup-norm relation of the two broad bases, the count is O(1+J/λ_p). Thus a general upper bound is O(J²/H2+1+J/λ_p).

**Moment and small orders.** The same shortest-relation product argument as the preceding refinement yields ∑_{p∈P} log p/λ_p ≪_S W^(2/3) for any prime set of mass W≥1. Every H2 is S-smooth. For fixed h=H2 all such primes divide A1^h−1; their total log mass is ≤h log A1. For smooth h≤H0, fixing the exponents of all but one base and summing the remaining geometric progression gives ∑h≪_S H0 log^(d−1)(2H0). This bound uses no restriction on the thin coordinates of h.

Use H0=B^(1/2) K^(5/2). Small-order mass times the broad packing bound is O_S(J² B^(1/2) K^(1/2) log^(d−1)(2J)), since H0 is polynomial in J in the asserted range. Large orders contribute O_S(J² B^(1/2) K^(1/2)+B K³+J B^(2/3)K²) by the full-rank volume bound, explicit singleton term, and shortest-relation moment. Sum dyadic K through Y and divide by the required prefix mass Y/3. We get

    # ≪ J² B^(1/2) Y^(−1/2) log^(d−1)(2J)
           + J B^(2/3) Y + B Y².

With Y=J^(2/3) B^(−1/9), the first and second terms balance at J^(5/3) B^(5/9), apart from logs. The singleton term is absorbed since B^(1/3)Y/J = J^(−1/3)B^(2/9)≤1 when B≤J^(3/2). This proves (1) with the stated uniformity. At most B thin tuples occur, giving

    O_{a,b,S}(J^(5/3) B^(14/9) log^(d−1)(2J))               (2)

for a fixed k with the thin ranges.

## Sum through the growing-defect sector

Group each thin exponent into a dyadic interval with upper endpoint C_i. There are O(log^(d−2)(2J)) choices and for nonempty groups B≤2^(d−2)(2J)^γ. By (2), for every k in the block range the count under B*≤M^γ is

    O(J^(5/3+14γ/9) log^(2d−3)(2J)).

Because log(2N/k)≍ J uniformly (positive k≪N), the actual combined block weight is at most

    O(J^(−1/3+14γ/9) log^(2d−3)(2J) · ∑_{1≤k≤exp((2J)^κ)} 1/k)
      = O(J^(−1/3+14γ/9+κ) log^(2d−3)(2J)).

This is summable over J=2^j under the displayed strict inequality. For polynomial k the harmonic factor is O(log J), giving the claimed γ<3/14. The estimate counts m,k pairs, not just distinct m; for a,b fixed each m in fact determines k. Finite initial blocks contain only finitely many tuples and positive defects, and the positive weight denominator cannot vanish because N=am+k>k.

## Checks and limitations

* Fixing the thin tuple before the congruence count is essential for general k. The exact quotient-order divisibility of the homogeneous defect-one problem is not used here.
* The positive-defect assumption is essential in the prefix proof; negative defects need a separate argument to ensure a strictly positive prefix gap.
* The mass of p|k is explicitly removed, and the range on κ ensures it is o(Y). We do not ignore the possibility of repeated prime factors in m.
* The count uses actual totient divisibility and the exact affine relation, not a claim that every smooth N or every congruence tuple is a solution.
* The singleton term is retained; a coset with one point does not contain a short nonzero difference. The dyadic B grouping and harmonic factor are both paid.
* This extends the two-wide-coordinate argument to arbitrarily many fixed support primes and stretched-exponentially growing positive defects. It remains restricted to a thin-product sector and fixed support. It provides no full-root contradiction or official verdict. Independent mathematical review of this paper note remains pending.
