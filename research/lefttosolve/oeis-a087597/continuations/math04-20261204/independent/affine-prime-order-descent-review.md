# Independent review of prime-order descent and the 487 exclusion

I verified the prime-support argument, both bounds at three, the complete period test at \(d=39{,}447\) under its stated output-denominator constraint, and the inclusive prime search. Under the assumptions of the [initial review](affine-largest-prime-review.md), the largest prime dividing the product \(de\) must be at least **56,598,313**. Here \(d\) is the reduced input slope denominator and \(e^2\) is the part of the output endpoint's denominator coprime to ten. This gives no lower bound on \(d\) alone. I have not tested candidate endpoints whose largest prime equals the new lower bound. This is an ordinary necessary condition within the affine family. A087597 remains open, and no Lean or official checker ran. [Reviewed supplement](../affine-positive/prime-order-descent.md)

## Prime support

Let \(\mathcal P\) consist of the prime divisors of \(de\). For \(p\in\mathcal P\), put
\[
M_p=\max\bigl(\{v_p(\operatorname{ord}_q(10)):q\in\mathcal P,\ q\ne p\}\cup\{0\}\bigr).
\]
For \(q\ne p\), passing from \(q\) to a power of \(q\) preserves this valuation: the order can gain only a factor dividing a power of \(q\). For \(p\ge7\), let \(t=v_p(10^{p-1}-1)\) and \(f=\operatorname{ord}_p(10)\). Since \(p\nmid(p-1)/f\), \(v_p(10^f-1)=t\). For any positive \(w\), the odd-prime binomial lifting formula gives \(v_p(10^{fw}-1)=t+v_p(w)\). In particular the \(p\)-valuation of the order modulo \(p^k\) is \(\max(0,k-t)\).

Write \(L\) for the least common multiple of the input and output periods and \(k=2\max(v_p(d),v_p(e))\). If \(k>t+M_p\), then \(v_p(L)=k-t>M_p\). Every non-\(p\) component order divides \(L/p\). The other prime factors in these orders cause no issue because division removed only a single factor \(p\). A shift by \(L/p\) therefore acts only on the powers of \(p\), with order \(p\) on at least one side. Its active tails are translated \(p\)-grids. The fixed/active and active/active comparisons from the initial review exclude these grids. This establishes \(k\le t+M_p\), even when \(p\) is not the largest prime. An ordinary \(p\ge7\) has \(t=1\) and \(k\ge2\), hence some different denominator prime \(q\) has \(p\mid\operatorname{ord}_q(10)\mid q-1\). In particular \(q>p\). Following such relations in a finite set terminates at a prime with \(t\ge2\).

## The two exponents at three

Put \(I=\max(0,2v_3(d)-2)\) and \(O=\max(0,2v_3(e)-2)\). These are the period exponents contributed by the local three-power moduli. Both are even. Let \(M=M_3\) include the three-parts of all other-prime orders.

* If \(O>M\) and \(O\ge I\), then \(v_3(L)=O\). The shift \(L/3\) fixes every other-prime component and gives an actual translated three-grid on the output. The input is fixed or an active three-grid. A fixed input produces constant two-digit output blocks, while the output grid has three distinct blocks. The earlier complete three-grid histogram comparison excludes two active grids.
* Suppose \(I>M+2\). The preceding argument gives \(I>O\) and \(v_3(L)=I\). If \(O\le I-3\), every other-prime component and the whole output are fixed by \(L/27\). Its 3-valuation is \(I-3\); thus the input multiplier minus one has valuation \(2+I-3=2v_3(d)-3\). The orbit has 27 different elements in one residue class modulo \(d^2/27\), giving an equally spaced 27-grid. A constant difference can occupy at most eighteen two-digit cells, with at most one grid point in each.
* The only other gap is \(O=I-2>M\). Shifting by \(L/9\) fixes the output and other-prime components while producing an input nine-grid. The initial finite check forces every sufficiently late output digit into \(\{0,1,5\}\). Shifting the **output's own period** by one third of that period fixes its other-prime components, because the reduced exponent \(O-1\) still meets \(M\). The resulting three-grid cannot fit in the allowed digit intervals. The union \([0,0.2)\) contains at most one grid point, as does \([0.5,0.6)\). This eliminates the second case.

We obtain \(I\le M+2\). If \(O>M\), the first case forces \(I>O\), so evenness would give \(I\ge O+2>M+2\). Thus \(O\le M\). The argument also covers a missing three-primary component, with its exponent zero.

## Restriction at 487

Direct modular exponentiation gave \(10^{486}\equiv42{,}453{,}252=1+179\cdot487^2\pmod{487^3}\). Modulo 487 the residues at exponents \(486,243,162\) are \(1,486,232\); since \(486=2\cdot3^5\), the order is exactly 486. Modulo \(487^2\) the same order certificates give \(1,237168,78152\). Thus \(t_{487}=2\), and if 487 is largest, \(v_{487}(d),v_{487}(e)\le1\). The actual decimal denominators \(d^2,e^2\) may contain \(487^2\). This distinction clarifies the phrase “in both denominators” in the source.

If another \(7\le p<487\) occurs, take the largest such \(p\). Smaller primes \(q\) cannot have \(p\) dividing \(q-1\), and \(\operatorname{ord}_{487}(10)=2\cdot3^5\) contributes no \(p\). Hence \(M_p=0\), contradicting the prime-support inequality for ordinary \(p\). The earlier prime sieve shows that all primes in this interval are ordinary. Since two and five are absent, the only remaining prime factors are 3 and 487. We have \(M_3=5\), giving \(I\le7,\ O\le5\). Their evenness gives \(v_3(d)\le4,\ v_3(e)\le3\), so \(d\mid81\cdot487,\ e\mid27\cdot487\).

The possibilities \(d=3,9,27,81\) are covered by the pinned W07 result, including the finite-prefix argument at three. I independently reconstructed all 487 relevant rotation orbits at \(d=487\) and all 1,461 at \(d=1461\). Reducing each full 486-digit cyclic difference word gave no square denominators. The previously reviewed computations cover \(d=4383,13149\). This leaves only \(d=39{,}447\) in the restricted branch. [W07](../cyclic/pinned-w07/endpoints/endpoint-results.md) · [1461 source](../cyclic/endpoint-review.md) · [Prior 4383 and 13149 audit](affine-487-denominator-review.md)

## Independent test at 39,447

The moduli \(A=6561\) and \(B=237169\) are coprime. Their ten-orders are \(729\) and \(486\), so the input period is \(1458\). Since \(e\mid27\cdot487\), the output period divides \(\operatorname{lcm}(81,486)=486\). This follows from the order modulo \(3^6\) and \(487^2\). It applies after its finite decimal prefix, including a stationary word if \(e=1\). The difference word obtained from the purely periodic input tail is itself periodic, so a mismatch anywhere on its cycle disproves a period dividing 486, even if the comparison point precedes an initially chosen late-digit alignment.

On the first component the eligible residues are \(5\) times the squares of units, equivalently units congruent to 2 modulo 3. Each of the classes \(2,5,8\bmod9\) is an entire rotation orbit of size 729. On the second, the order modulo 487 is 486, and remains 486 modulo \(487^2\). Each full orbit has a unique representative congruent to 5 modulo 487. All such representatives are eligible because their quotient by 5 is 1 modulo 487 and that square root lifts to \(487^2\). Since ten is a nonsquare modulo 487, exactly half of each orbit is eligible. The Chinese remainder theorem lifts both square-root conditions at once, so the eligible product really is the Cartesian product. The \(729\)- and \(486\)-cycles give 243 different relative phases modulo \(\gcd(729,486)\). Every combined orbit therefore has 729 eligible positions among its 1,458 positions. This gives \(3\cdot487\cdot243=355{,}023\) full orbits and \(258{,}811{,}767\) eligible residues.

The original program enumerates all three small-component cycles and all 487 big-component cycles from eligible starts, and rotates the big component through 243 phases. Including an ineligible representative on some phases is sound because square-endpoint periodicity is invariant under rotation. It computes each two-digit prefix directly from the CRT remainder modulo \(AB\) and compares adjacent differences at positions \(i,i+486,i+972\), \(0\le i<486\). Agreement for all three positions in every triple is equivalent to a cyclic period dividing 486. My run reproduced the original receipt exactly with empty stderr and exit zero. [Original test](../affine-positive/remaining_487.py) · [Receipt](../affine-positive/remaining-487.json)

I also used a different, explicit choice of representatives. For \(t=2,5,8\), \(0\le j<243\) and \(0\le k<487\), take the CRT solution
\[
r\equiv 10^j t\pmod A,\qquad r\equiv 5+487k\pmod B.
\]
Every chosen point is eligible. For each \(k,t\), a shift preserving the fixed large coordinate is a multiple of 486; modulo 729 those shifts fill the subgroup generated by 243. Thus the chosen \(j\)'s exhaust the relative phases once. I computed the two successive digits of a remainder by two integer long-division steps and tested the three positions above. No orbit survived. For first mismatch offsets 0 through 13 the independent counts were
\[
284018,\ 42604,\ 17042,\ 6818,\ 2716,\ 1098,\ 442,\ 171,\ 65,\ 30,\ 13,\ 4,\ 1,\ 1 .
\]
They sum to 355,023. The mismatch offset depends on the chosen representative; the original receipt gives a different offset histogram and the same zero-survivor result. This excludes the final denominator only when the joint largest prime is 487.

## Prime scan and scope

The frozen Eratosthenes sieve includes both endpoints from 7 to 56,598,313. It crosses out multiples starting at \(i^2\), then checks each remaining prime by binary modular exponentiation. The modulus \(p^2<2^{52}\) fits in 64 bits, and multiplication of residues promoted to unsigned 128 bits is exact. A clean compilation and execution reproduced the 110-byte JSON with zero exit status and empty stderr. Of 3,371,848 primes exactly 487 and 56,598,313 passed the depth-two congruence. Together with the 487 exclusion this yields the stated lower bound on the largest **joint** prime. No conclusion on the existence or nonexistence of an endpoint at 56,598,313 enters this review.

| Frozen item | SHA-256 |
|---|---|
| [Prime-order descent proof](../affine-positive/prime-order-descent.md) | 14a66e648ef8f6a5c03bffd8a74aa2ae7eeb8c7c4c0024ae3886371ba525efe7 |
| [Final 487-branch CRT source](../affine-positive/remaining_487.py) | c975334a7429e1ba53c8104612dd9c8747818928fbdf9b2dc6e83c8f3540cc23 |
| [CRT receipt](../affine-positive/remaining-487.json) | d74a0c1735982449fc435e6a3f93f3493be14ede7246a3d1e6dcd9c6bec505c3 |
| [Inclusive prime scan](../affine-positive/wieferich_bound.cpp) | 76044827e05a7a5ae634a0a4e69ecc5a9beb31c46937149d1ef634da06ca7c3c |
| [Prime scan receipt](../affine-positive/wieferich-bound.json) | f621af58cb9cebece7246a198bd2205b1689ba6aef5458b14967f90b95c83530 |
| [Initial largest-prime review](affine-largest-prime-review.md) | b73d3f753be84dbfa87067cc391e716e12943c6e362b8690c1b1e68f5a9443ca |
