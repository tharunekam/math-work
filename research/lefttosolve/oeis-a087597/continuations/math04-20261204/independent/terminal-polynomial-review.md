# Independent review: polynomially varying terminal roots

The coordinator independently checked the written terminal-polynomial obstruction. The argument is sound, with the stated finiteness scope. It gives neither an effective last exceptional exponent nor a bound for irregular terminal sequences, and it does not prove the original A087597 conjecture.

| Source | SHA-256 |
|---|---|
| [Terminal-polynomial proof](../fresh-positive/terminal-polynomial-obstruction.md) | `af6e66d989c15f0a4fcbefd0980452180982290d6191b3b315b3ca3329d13293` |
| [Previously reviewed square-at-powers lemma](../pell/sparse-exponents.md) | `6f39a28ca5641dd16925cc923811b0783bc3195f6ee393b2a0df203009250a96` |

## Exact claim

For a fixed nonconstant integer polynomial \(R\), only finitely many \(k\ge0\) can give an odd value \(r=R(10^k)\) whose specified signed terminal word reads to \(5s(s+1)\), with \(s\) a nonnegative integer. Neither the sign of \(r\) nor divisibility by three is needed: the terminal condition uses \(r^2\).

If the constant coefficient is even, positive exponents cannot give odd values. If it is odd, replacing the argument by \(10^H X\), with \(H\ge4\), makes every nonconstant coefficient divisible by 80. The replacement removes only finitely many exponents. It fixes the units digit of \((9-R(10^k)^2)/8\) modulo ten and makes every coefficient of the signed polynomial integral.

## Finite words and block separation

At a current digit \(d\), the next digit is the unique \(d'\in\{0,\ldots,9\}\) congruent to \(d+e\) modulo ten. The next residual is \((e+d-d')/10\). Its magnitude strictly decreases when \(|e|>1\). The only nondecreasing boundary cases at magnitude one, \((e,d)=(1,9)\) and \((-1,0)\), reach zero one step later. Thus every signed coefficient yields a finite digit word for every possible incoming digit.

There are finitely many coefficients. After reading them successively, choose a block width longer than every resulting word. Contributions from subsequent coefficients are multiples of the block base and cannot change the preceding recursion. At the end of a coefficient word the residual is zero, so filling the intervening positions gives only zero jumps and preserves the outgoing digit. The resulting unsigned value is therefore exactly an integer polynomial \(B(10^k)\) for every sufficiently large \(k\). Its coefficients are nonnegative. A nonzero signed coefficient cannot produce an all-zero unsigned word, so \(\deg B=2\deg R\).

## Square inference and contradiction

Infinitely many admitted terminals would give infinitely many squares of \(1+4B(10^k)/5\). Its constant is at least one. The archived square-at-powers lemma consequently makes this polynomial a rational square, so \(B=5S(S+1)\) for a rational polynomial \(S\). The leading coefficient of \(B\) is \(5b^2\), where \(b\ne0\) is rational, while the corresponding signed coefficient is \(-a^2/8\), where \(a\ne0\) is the leading coefficient of the shifted input polynomial.

For each nonzero signed/unsigned word pair, remove its common trailing decimal zeros. The first remaining signed digit is the first unsigned digit up to sign modulo ten. At least one of the primes two and five is absent from that digit, and at that prime the two complete word valuations agree exactly. This uses no assumption about the incoming or outgoing digit.

At the agreeing prime \(p\), the alleged leading coefficients would satisfy
\[
2v_p(a)-3v_p(2)=2v_p(b)+v_p(5).
\]
At two the left side is odd and the right side even. At five the left side is even and the right side odd. Rational coefficients cause no exception because their prime valuations remain integers. Both possibilities contradict equality. This completes the finiteness proof.

The final extension to rational polynomials is valid exactly under the author's condition that a fixed substitution \(X\mapsto10^H X\) makes the polynomial integral and leaves an odd integral constant. It does not cover arbitrary rational denominators. This review uses ordinary mathematical reasoning and the already reviewed sparse-square theorem. No new Lean or official checker run occurred.
