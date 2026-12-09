# Distinguished wheel-prime content restriction

**Scope:** isolated support for the registered Erdős 647 owner. No principal state, operations registry, site claim, or upstream submission is changed. The root remains open.

## Exact reduction

Suppose an attaining even index has the already verified square-class form
\[
r=q s^2,\qquad q\text{ an odd prime},\quad q\nmid s,
\]
and write \(\tau(m)=\#\{d:d\mid m\}\). Coprime multiplicativity gives
\[
\tau(r)=\tau(q)\tau(s^2)=2\tau(s^2).
\]
If \(W=360360\mid n\), \(q\mid W\), and \(r+\tau(r)=n+2\), then
\[
q\mid n,\quad q\mid r,\quad
2\tau(s^2)=\tau(r)=n+2-r\equiv2\pmod q.
\]
Since \(q\) is odd,
\[
\boxed{\tau(s^2)\equiv1\pmod q.}
\]

In particular, in the Euler product
\[
\tau(s^2)=\prod_{p^e\parallel s}(2e+1),
\]
no factor \(2e+1\) can be divisible by \(q\). This is a uniform restriction on the exponent vector of the square part, not a finite search.

### Immediate dyadic consequences

If \(q=3\) and \(v_2(s)=1\), then the factor \(2v_2(s)+1=3\) divides \(\tau(s^2)\), contradicting the boxed congruence. Thus the \(q=3\) square-class branch must have \(v_2(s)\ne1\). More generally, for any \(q\in\{3,5,7,11,13,17\}\) dividing \(W\), the dyadic exponent \(a=v_2(s)\) cannot satisfy \(q\mid(2a+1)\). This excludes one residue class of \(a\) modulo \(q\) for each distinguished wheel prime.

## Lean engineering

The Lean source formalizes the endpoint congruence from the exact divisor-count multiplicativity bridge htau. The bridge follows from Nat.Coprime.card_divisors_mul because q is prime and q does not divide s. The source is a **draft only**: this environment has no lake or lean, so no kernel verdict is claimed.

## Independent arithmetic replay

Python and a separate BigInt JavaScript implementation check 180 exponent-vector instances for q in {3,5,7,11,13,17}, confirming the divisibility equivalence and the 33 cases where the dyadic factor itself is divisible by q. These are regression tests of the congruence, not a proof of the general theorem and not evidence that any candidate is a strict record.

## Residual gap

For q outside W, the wheel gives no direct divisibility of q into n. For q inside W, the product congruence constrains the exponent factors but does not determine their product or rule out all exponent vectors. It does not control the intervening scores tau(n-j), so it is not a root obstruction. Next use the product congruence together with the exact shift factorizations (not merely a dyadic residue test), or return to actual all-intervening-index divisor bounds.
