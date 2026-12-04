# The input denominator 56,598,313 at its own joint prime cap

Set \(Q=56{,}598{,}313\). For \(U=a^2/(2d^2)\), with \(d=Q,\ a>0,\ \gcd(a,d)=1\), the proposed positive rational-square endpoint is impossible **under the assumption that the largest prime dividing \(de\) equals \(Q\)**. Here \(e^2\) is the part of the reduced output denominator coprime to ten. I verified the half-period proof and independently replayed the exact orbit test. The conclusion leaves open the same input denominator with a larger prime in \(e\), other input denominators at this prime cap, and the original A087597 infinitude question. This review makes no claim about \(d=3Q\) or \(d=7Q\). No Lean or official checker ran. [Frozen source note](../affine-positive/exceptional-q.md)

## From the prime cap to an output period

The [reviewed prime-order descent](affine-prime-order-descent-review.md) implies that each ordinary prime \(p\ge7\) in \(de\) lies below another prime \(r\) in the support with \(p\mid\operatorname{ord}_r(10)\). Following this strict increase ends at an exceptional prime. Under the cap those exceptional primes are 487 and \(Q\). Include three separately, discard two and five, and recursively include prime factors of each order. The resulting superset of the joint support is
\[
\{3,7,11,13,23,31,127,487,599,Q\}.
\]
This only uses inclusion in the displayed set. It does not presume every candidate prime occurs in an endpoint.

I reproduced the order-table JSON byte for byte and recomputed all orders independently. The pairs of orders modulo \(p,p^2\), in the displayed sequence of primes, were \((1,1),(6,42),(2,22),(6,78),(22,506),(15,465),(42,5334),(486,486),(299,179101),(Q-1,Q-1)\). Moreover
\[
Q-1=2^3\cdot3\cdot31\cdot127\cdot599,\qquad
10^{Q-1}\equiv1+8{,}959{,}218\,Q^2\pmod{Q^3}.
\]
Consequently \(v_Q(10^{Q-1}-1)=2\), and the joint-prime theorem gives \(v_Q(e)\le1\). [Order source](../affine-positive/exceptional_support.py) · [Receipt](../affine-positive/exceptional-support.json)

After the finite preperiod, the reduced input tail with \(d=Q\) has exact denominator \(Q^2\) and exact decimal period \(L=Q-1\). Every output difference digit is obtained by applying the same function to consecutive input digits, including the join from the last digit back to the first. Its cyclic word therefore has period dividing \(L\). A nonterminating rational tail with denominator \(e^2\) has exact period \(\operatorname{ord}_{e^2}(10)\). A stationary all-zero or all-nine digit tail has denominator one after the preperiod. Among the table entries, the only prime-square orders dividing \(L\) are those of three and \(Q\). Since \(\operatorname{ord}_{3^4}(10)=9\nmid L\), we obtain \(e\mid3Q\). The note's additional implication \(Q\mid e\Rightarrow Q\mid d\) at this cap also follows: every smaller prime in the support table has order with 2-valuation at most one, while \(L\) has 2-valuation three, and odd-prime-power lifting preserves the 2-part.

## Why the half-period suffices

The half-period is \(H=L/2=28{,}299{,}156\), an even integer. The element \(10^H\bmod Q^2\) has order two; directly it is \(Q^2-1=3{,}203{,}369{,}034{,}445{,}968\). The roots of \(z^2=1\bmod Q^2\) are just \(\pm1\), since an odd prime cannot divide both \(z-1\) and \(z+1\). A unit remainder \(r/Q^2\) in the input tail is therefore sent to \(1-r/Q^2\) by the shift \(H\). Neither fraction terminates in base ten, so their digits are exact nine's complements term by term. For cyclic input digits \(u_i\) and difference digits \(v_i=|u_i-u_{i+1}|\),
\[
u_{i+H}=9-u_i,\qquad v_{i+H}=v_i .
\]
The equality includes the edge across the cyclic boundary and is invariant under rotating the start by a fixed number of digits. A finite prefix before the repeating tail has no effect. If \(Q\mid e\), then \(\operatorname{ord}_{Q^2}(10)=2H\) would divide the output period, contradicting its divisibility by \(H\). Thus \(e\mid3\). The possible denominators 1 and 9 have stationary decimal tails. In particular every actual difference in the cyclic word equals some fixed \(\delta\), including either representation of a terminating endpoint.

Summing \(H\) consecutive input-digit increments now gives \(u_{i+H}-u_i\). Each increment is \(+\delta\) or \(-\delta\), with the same parity even when \(\delta=0\). Since \(H\) is even, the sum is even. But complementarity gives \(u_{i+H}-u_i=9-2u_i\), an odd integer. This proves the exclusion independently of the large orbit enumeration.

## Exact enumeration

The orders of ten modulo \(Q\) and \(Q^2\) both equal \(L\). Reduction modulo \(Q\) therefore maps every unit orbit bijectively onto the \(Q-1\) nonzero classes modulo \(Q\). Each orbit has exactly one unit congruent to one modulo \(Q\); the \(Q\) values \(r_j=1+jQ,\ 0\le j<Q\) represent them all. Every orbit meets the post-tenths input coset \(5a^2\). Ten is a nonsquare modulo \(Q\) by primitivity, so successive positions alternate between its two unit square classes. Each unit square modulo \(Q\) lifts to a unit square modulo \(Q^2\) by solving the linear correction to its root. A rotation may move a representative outside the input coset, but the reduced denominator of the cyclic difference word is unchanged. This comparison tests cyclic fractions with denominator dividing \(9Q^2\), a necessary property before any finite-prefix square test.

Let \(D=9Q^2=28{,}830{,}321{,}310{,}013{,}721\), and let \(C\) be the integer encoded by the first eighteen adjacent differences. The code reads **nineteen** input digits starting at \(r_j/Q^2\). Leading zeros are retained by place value. For candidate numerator \(v\), exact prefix agreement requires
\[
 CD\le10^{18}v<(C+1)D.
\]
The candidate is \(\lceil CD/10^{18}\rceil\), and there is at most one because \(D/10^{18}<1\). After acceptance of the upper inequality, \(10^{18}v-CD\) is the correct remainder for the next output digit. All nonintegral fractions with denominator dividing \(D\) are purely repeating since \(D\) is coprime to ten. The repeated all-nines word for one is the sole upper-endpoint convention that could evade this prefix test. Its existence would force alternate input digits 0 and 9 throughout the cyclic word, inconsistent with exact input period \(L>2\). The full run also recorded zero all-nine eighteen-digit prefixes. Zero is included by the lower inequality.

The input cyclic differences and any surviving candidate decimal expansion have period dividing \(L\). Agreement for \(L\) digits would establish exact equality for this cyclic criterion, without establishing squareness of the complete endpoint. The implementation proceeds beyond the initial prefix only for a candidate, then stops at its first mismatch or after one full period. It never treated an eighteen-digit match as a success. Prefix-denominator products are below \(10^{18}D<2^{115}\), safely within the promoted unsigned 128-bit arithmetic. Tenfold input and candidate remainders are below \(10D<2^{59}\), within the 64-bit type.

I compiled and ran the frozen C++ program on \(j=0,\ldots,Q-1\). Compilation and execution exited zero with empty stderr; stdout matched the 311-byte receipt exactly. All **56,598,313** orbits were tested, **1,630,782** had an eighteen-digit candidate, the longest match was **24** digits, and none matched one period. I independently calculated the first 28 difference digits by taking a 29-digit fixed-point quotient directly, and compared each candidate with an independently formed 28-digit quotient. Three disjoint windows, each of 3,000 representatives, matched the original program on both candidate count and longest agreement.

| First \(j\) | Last \(j\) | Eighteen-digit candidates | Longest agreement |
|---:|---:|---:|---:|
| 0 | 2,999 | 93 | 20 |
| 12,345,678 | 12,348,677 | 104 | 20 |
| 56,595,313 | 56,598,312 | 90 | 19 |

## Frozen inputs

| Item | SHA-256 |
|---|---|
| [Proof](../affine-positive/exceptional-q.md) | 91250bbb6f044d533a1331421e0bd61bbca5cb1a004899450219ce1544c0c5ee |
| [Orbit test](../affine-positive/exceptional_prime_orbits.cpp) | 86bc05c07d9b31cf5c7a911a20a52998d9c5b18b9e458f26e2f9b525198d4ddc |
| [Orbit receipt](../affine-positive/exceptional-q-orbits.json) | 5e677aa515c669d6880bec392f8ac5063641b63becc28f03fea0a22f40940d23 |
| [Support calculation](../affine-positive/exceptional_support.py) | 384157f3e7227ce077de5f795b204539bc7b0d2f4e17d254606ab81b1ebbf41a |
| [Support receipt](../affine-positive/exceptional-support.json) | c32e5d8d0d34063a83c9f9dc5b951e406d8a7052b4b70ebbcb90441888ae1189 |
| [Prior support and prime scan review](affine-prime-order-descent-review.md) | 925ac53a74f104dd835e040712ae6df032897ee5f0034e466e9d2ed0bb5ba92b |
