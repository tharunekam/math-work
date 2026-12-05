# Quartic tests with square leading and constant discriminants

Let T(n)=n(n+1)/2 and let D be the decimal adjacent-difference transform. For (a,b) in {(4,−5),(10,−2),(10,2),(20,−1),(20,1)}, put

    P(X)=(11aX⁴+bX²+gX+11p)/33,    1≤|g|≤2,000,    |p|≤30,000.

For each fixed polynomial in this box, only finitely many exponents k can give a natural index P(10^k) with T(P(10^k)) and its decimal difference both triangular. The box contains 1,200,020,000 parameter choices. Of these, 72,721,211 have integral indices on some parity class. Every one of the five leading pairs passes the exact square-leading-coefficient test, and 77,573 distinct integral families also pass the square-constant-term test. The exact evaluation at a stabilizing exponent eliminates every one of those remaining families on each admissible class. This result addresses an infinite-family construction, and allows isolated hits.

## Positive leading and trailing controls

The five leading pairs come from the [constant-difference-two construction](CONSTRUCTIVE_WALKS.md). Their leading coefficient is α=a/3 and next coefficient β=b/33. The upper digit limiting word has repeated digit 8, 5 or 2 respectively. At the next nonzero scale its correction word is a two-cycle with each difference 2, including the boundary. Consequently D(T(P(X))) has positive leading coefficient K=2/9 on a stable class and 8K=(4/3)². All choices in this test satisfy this necessary condition.

For X=10^k, integrality of P is equivalent to

    11(a+p)+b+g ≡ 0 (mod 3),    b+(−1)^k g ≡ 0 (mod 11).

At most one parity can hold because b is nonzero mod 11. Among 3,636 eligible (a,b,g) triples across both parities, the mod-3 condition admits 72,721,211 pairs with p in the box.

The constant term δ=p/3 gives T(δ)=w/9, where w=p(p+3)/2 is an integer. Its low 10-adic digits can be computed without division by a nonunit. Repeatedly take the digit d in [0,9] congruent to −w mod 10 and replace w by (w−9d)/10. This follows by splitting w/9=d+10·w'/9. The process enters [−9,0] and stays at one state forever: outside that interval any positive w decreases until it enters it or reaches zero; for w≤−10 the next state is at least w+1, and remains nonpositive. All higher digits are then equal. Applying adjacent absolute differences to these low digits gives an ordinary nonnegative integer H₀.

On an integral stable class the least r+1 digits of T(P(10^k)) tend to those of T(δ) for each r. This follows by rational polynomial evaluation at X=10^k, which tends to zero in both Q₂ and Q₅. The least r digits of the difference are determined by those r+1 input digits when the input grows. Hence the stabilized polynomial H representing D(T(P(X))) has H(0)=H₀, by equality of its rational 10-adic limit. An infinite square family would force 8H+1 to be a rational polynomial square by [the rigidity criterion](../RIGIDITY.md), so 8H₀+1 must be an integer square. Among the 60,001 integers p, exactly 64 pass this test. After intersecting with the two integrality congruences, 77,573 distinct families remain.

## A uniform search exponent

All coefficients of M=T(P) have denominator dividing 2178=2·9·121 and total absolute value below 10⁸. For example, one bounds the sum of absolute coefficients using (u²+u)/2 where u is the sum of absolute coefficients of P. For k≥1 the residue of X modulo 2178 depends only on k modulo 22, since 10 has order 22 modulo 121 and order 1 modulo 9. For k≥88, the negative powers in M(X)/X^i have magnitude less than 10⁸/(X−1)<1/2178. If they are nonzero their first nonzero coefficient fixes the sign: after factoring the corresponding negative power the remaining tail has the same small bound. Thus floor(M/X^i) equals its polynomial part plus a fixed correction in (−1,0] or the endpoint −1. The sign accounts for possible borrowing. Consecutive floors give a base-X block λX+μ with 0≤λ≤1, denominator of λ dividing 2178 and |μ|≤10⁸+1, for every fixed position and residue class.

Its padded k decimal digits stabilize in the following precise sense. The expansion of λ has preperiod ≤1 and period dividing 22. Adding the fixed integer difference between λX+μ and floor(λX) can change only the final ten digits plus a carry or borrow. If the repeating part is nonterminating, that adjustment stops within another 22 digits, since neither a zero run nor a nine run can extend over the whole period. If λ terminates, a borrow from a fixed prefix creates a run of nines; the alternative is a run of zeros. The endpoint λ=0 gives a padded fixed integer and λ=1 a fixed integer below X by a bounded amount. Thus the fixed prefix, final edited suffix, and the phase of any interior repeated word are constant on the class through all k≥88. This threshold leaves room for both boundary pieces and a full 22-digit period. In the highest nonzero block leading zero removal either exposes a fixed suffix or removes a fixed number of positions.

Each difference block has fixed boundary digits and a fixed repeated word of length dividing 22; its value is affine in 10^k by summing the geometric progression. Concatenation of the blocks multiplies by fixed powers of 10 and by powers of X. There is therefore a single rational polynomial H on each class already from k=88. If such a class has infinitely many hits, 8H+1 is an exact rational polynomial square, and its evaluation at the class representative between 88 and 109 must be an integer square.

## Two exact replays

Each of the 77,573 families has one admissible parity and eleven residues of that parity modulo 22. This gives 853,303 required evaluations. The even representatives have 38,784 candidates apiece and the odd representatives 38,789 apiece. No evaluated discriminant is square.

The [GMP program](quartic_screen.cpp) uses the 10-adic digit recurrence, a residue sieve mod 30030 and GMP's integer square test. It passed 95,281 values to the exact final test. The [independent JavaScript program](quartic_verify.mjs) obtains the constant digits by inverting 9 modulo 10^18, checks explicitly that the high tail is constant, applies different low-digit and modulus filters and tests final candidates by integer Newton iteration. It loops over the coefficients in a different order and independently recomputes every tested triangular value. See [the receipt](quartic-receipt.json) for the per-class agreement and exact commands.
