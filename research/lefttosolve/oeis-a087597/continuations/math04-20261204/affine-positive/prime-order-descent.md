# Prime-order descent and exclusion of largest joint prime 487

Retain the positive rational-square affine endpoint of the [largest-prime theorem](largest-prime-endpoint.md). Write \(\mathcal P\) for the prime factors of the two decimal-period denominators \(d^2,e^2\). For each \(p\in\mathcal P\) set
\[
   M_p=\max\bigl(\{v_p(\operatorname{ord}_{q}(10)):q\in\mathcal P, q\ne p\}\cup\{0\}\bigr).
\]
Replacing \(q\) by \(q^k\) in these other-prime orders does not change their \(p\)-part. Indeed the kernel of reduction of unit groups modulo \(q^k\) to modulus \(q\) has \(q\)-power order. For \(p\ge7\) and \(t_p=v_p(10^{p-1}-1)\), the following necessary bound holds:
\[
      2\max(v_p(d),v_p(e))\le t_p+M_p.
\]

To prove it, the \(p\)-valuation of \(\operatorname{ord}_{p^k}(10)\) is \(\max(0,k-t_p)\). For the derivation, let \(f=\operatorname{ord}_p(10)\mid p-1\); multiplying its exponent by the \(p\)-unit \((p-1)/f\) preserves \(v_p(10^f-1)=t_p\). For any multiplier \(s\), expansion of \((10^f)^s\) gives \(v_p(10^{fs}-1)=t_p+v_p(s)\) (first a multiplier prime to \(p\), then repeated multipliers \(p\)). If the displayed bound failed, the \(p\)-valuation of the least common multiple \(L\) of the two decimal periods would exceed \(M_p\). Shifting by \(L/p\) then kills the action on every prime-power factor other than \(p\), while at least one \(p\)-part is active. Each active orbit is a translated \(p\)-grid by the same residue-class proof as in the largest-prime theorem. The word comparison rules this out. In particular an ordinary prime \(p\ge7\), with \(t_p=1\), can occur only if some larger denominator prime \(q\) has \(p\mid\operatorname{ord}_q(10)\mid q-1\). Following such primes upward must end at an exceptional prime with \(t_q\ge2\).

## Three-primary exponents

Put \(I=\max(0,2v_3(d)-2)\), \(O=\max(0,2v_3(e)-2)\), and use \(M_3\) as above, or the same formula when three is absent. Then
\[
      O\le M_3,\qquad I\le M_3+2.
\]
If three is absent the inequalities are immediate. Otherwise suppose first \(O>M_3\) and \(O\ge I\). Shifting by \(L/3\) keeps every non-three component fixed, makes the output an active three-grid, and makes the input fixed or an active three-grid. Both are impossible by the three-grid output check in the prior theorem. Thus, if an exponent exceeds \(M_3\), the input exponent must be the strictly larger one.

Suppose \(I>M_3+2\). If \(O\le I-3\), shifting by \(L/27\) fixes every other-prime tail and the output while giving a translated 27-grid on the input. For this assertion, \(v_3(L)=I\); the shift gives an orbit of length 27 and all its numerators agree modulo the input denominator divided by 27, using \(v_3(10^t-1)=2+v_3(t)\) and the fixed other-prime factors. A constant first difference can fill at most eighteen points of a 27-grid since each two-digit interval has length \(1/100<1/27\). In the remaining case the evenness of \(I,O\) and \(I>O\) force \(O=I-2>M_3\). Shifting by \(L/9\) now fixes the output and gives an active input nine-grid. Hence every sufficiently late output digit lies in \(\{0,1,5\}\), by the nine-grid check. In the output's own period, a shift by one third of that period has three-adic valuation \(O-1\ge M_3\), giving a three-grid while fixing its other factors. No translate of three equally spaced points has all first digits in \(\{0,1,5\}\): at most one of the three points can lie in the union of the intervals \([0,1/10)\) and \([1/10,2/10)\), because their union has diameter below \(1/3\); the interval \([5/10,6/10)\) can hold only one. This contradiction proves \(I\le M_3+2\). If \(O>M_3\), it must be strictly smaller than \(I\) and both exponents are even, which would imply \(I\ge O+2>M_3+2\). This proves the output bound as well.

These formulas bound the denominators for any given finite joint prime support. They do not bound the greatest exceptional prime in advance.

## Largest prime 487

The modular residues
\[
  10^{486}\equiv 1+179\cdot487^2\pmod{487^3},\qquad
  \operatorname{ord}_{487}(10)=486=2\cdot3^5
\]
give \(t_{487}=2\). The order assertion follows by directly testing exponent 486 and its quotients by its two prime divisors. Hence the 487-exponent in both denominators is at most one if it is their largest prime. Any further prime \(p\ge7\) is ordinary by the certified sieve through 487. Taking the largest such \(p<487\), none of the smaller primes can contribute \(p\) to its order, and 487's order is prime to \(p\). The prime-order bound excludes it. Thus the only possible primes are three and 487. Now \(M_3=5\) and the three-primary bounds give \(v_3(d)\le4,\ v_3(e)\le3\). Consequently \(e\mid13149=27\cdot487\), while \(d\) divides \(81\cdot487\). The earlier cyclic checks cover all resulting \(d>1\) except \(39447=81\cdot487\): the inputs with no 487 and \(d=487\) are within W07's range, \(1461\) was checked separately, and \(4383,13149\) appear in the new targeted receipt. For \(d=3\) one additionally uses W07's finite-prefix argument, since its cyclic derivative is zero. [Prior endpoints](../cyclic/pinned-w07/endpoints/endpoint-results.md) · [1461](../cyclic/endpoint-review.md) · [4383 and 13149](wieferich-487-cycles.json)

For \(d=39447\), the two coprime component moduli are \(6561=81^2\) and \(237169=487^2\). Their input periods are 729 and 486, respectively, so the input period is 1458. As \(e\mid13149\), any permissible output cyclic period divides 486. On the first component the allowable residues \(5a^2\) occupy three entire rotation orbits of length 729. On the second they occupy alternating positions of 487 orbits of length 486. These membership statements are checked from all squares of units on each component. Eligible product residues are exactly their Cartesian product by the Chinese remainder theorem. A pair of component orbits breaks into \(\gcd(729,486)=243\) simultaneous rotation orbits, represented by all relative shifts modulo 243. Each contains 729 eligible residues, since parity alternates on the second orbit and the first orbit has no restriction. A representative need not itself be eligible to test the cyclic period of its full orbit.

For each of the 355,023 product orbits, compare its successive cyclic difference digits at offsets \(i,i+486,i+972\) until the first disagreement or until 486 offsets match. No orbit passed, covering 258,811,767 eligible residues. Every rejection occurred by offset 13 inclusive. Thus \(d=39447\) also fails **when the joint largest prime is 487**. Output denominators with larger prime factors are outside this CRT test. [CRT program](remaining_487.py) · [Full scoped receipt](remaining-487.json)

Combining this result with the pure-three case and the leading square condition, any positive rational-square affine endpoint requires a largest joint prime strictly exceeding 487. An explicit sieve tested all 3,371,848 primes from seven through 56,598,313, inclusive. The only primes passing \(10^{p-1}\equiv1\pmod{p^2}\) were 487 and 56,598,313. It uses the ordinary Eratosthenes sieve and repeated squaring, with every multiplication performed in an unsigned 128-bit integer; the moduli at most \(56{,}598{,}313^2\) leave ample room for their squared residues. Therefore the largest joint prime of a positive affine endpoint must be at least **56,598,313**. This is not a lower bound on the input denominator alone and it gives no solution of the original infinitude problem. [Prime sieve](wieferich_bound.cpp) · [Sieve result](wieferich-bound.json)
