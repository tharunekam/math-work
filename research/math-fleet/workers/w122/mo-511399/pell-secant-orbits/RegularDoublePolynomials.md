# All positive polynomial sections of the regular double family

The earlier ../generic-elliptic-surface/GenericRank.md classifies every polynomial input over C(B) using the geometric Mordell–Weil group. Here is an elementary proof of its eventually positive rational-polynomial part. Consider (1,B,(B−1)²) over Q(B). The only polynomial abscissas x∈Q[B] that are eventually positive as B→+∞ and for which F=(1+x)(1+Bx)(1+(B−1)²x) is a rational-function square are B−3 and B/4−1. These give the integer inputs in RegularSmallMultiples.md on B divisible by four. The classification concerns identities on the whole pencil. Isolated square-valued specializations of other functions remain possible.

A positive constant x gives F of odd degree three, so cannot qualify. For a nonconstant x of degree d with positive leading coefficient, deg F=3d+3 must be even, so d is odd. The possible common roots of the first and second factors occur only at B=1, of the first and third at B=0,2, and of the second and third at roots of Q=B²−3B+1. This last quadratic is irreducible. Because 1+Bx has even degree, any odd multiplicity at B=1 could not be paired within its squarefree part: its only other possible odd roots form the conjugate pair of Q. Thus it has no odd multiplicity at 1. Neither does the first factor, since the third is 1 there. The first factor has odd degree and odd support exactly one of T=0,2. The second has squarefree part C=1 or Q. Evaluation of the second at zero, where both possible C have value 1, forces its scalar squareclass to be trivial. Leading coefficients of all three original factors agree, and every displayed multiplier is monic. Therefore there are U,V,W in Q[B] with

    1+x=(B−T)U²,   1+Bx=C V²,   1+(B−1)²x=(B−T)C W².

For T=0 and C=Q, equality of the first two values at B=1 forces U(1)²=−V(1)²=0. Both factors would vanish to even positive order at 1, although their difference (B−1)x then has a simple zero. For T=2 and C=1, x(2)=−1 would give V(2)²=−1. Thus only two cases remain.

With T=0,C=1 one has (V−BU)(V+BU)=1−B. Both factors have degree at most one, hence U is constant. Write x=pB−1. Then 1+Bx=pB²−B+1 is a square only for p=1/4. The third factor is B times the square (B−3)²/4, which verifies the section.

With T=2,C=Q put t=B−1. Taking the difference of (B−1)²(1+Bx) and B(1+(B−1)²x) and cancelling Q gives

    (tV)²−(t²−1)W²=1.
    (t²−1)U²−(t²−t−1)V²=t.

The affine coordinate ring of z²=t²−1 is Q[w,w⁻¹] with w=t+z. Its norm-one units are ±wⁿ. Thus tV=±T_n(t) where T_n is the Chebyshev polynomial of the first kind and n can be chosen nonnegative. Divisibility by t excludes even n, including zero. If n≥3 there is a root t=cos(π/(2n)) strictly between zero and one, so the second equation gives U(t)²=t/(t²−1)<0. Hence n=1, V²=U²=1 and x=B−3. Direct substitution gives 1+x=B−2, 1+Bx=Q and 1+(B−1)²x=(B−2)Q, completing the proof.
