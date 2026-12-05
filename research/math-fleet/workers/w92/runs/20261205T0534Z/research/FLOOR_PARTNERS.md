# Exact partners in the second prime criterion

Put `s=2^(k+1)-1`, `u=p-s`. For an integer `0 ≤ b < s`, divide `(s-b)p` by `u` to obtain quotient `q` and remainder `r`. Set `Y=b*p+r`. Then

```text
u*q + Y = s*p
excess = s + Y
excess < q  iff  (u+1)*Y < s²
```

If `1 ≤ r < u`, then `excess mod p = s+r ≥ s+1`. In particular the exact cutoff above replaces the primality-independent inequalities in R2 with an integer test on the remainder. The proof uses `s*p = s² + u*s` and multiplication of `s+Y<q` by positive `u`.

There is a family where these tests are automatic. Let `p=s+u` be an odd prime, let `u>0` be even, and take even `b≥2` with `(b+1)u+b ≤ s`. Both `s-b` and `p` are odd, so the remainder modulo even `u` is positive. The bound yields `s-b≥(b+1)u`, hence `q≥(b+1)p`. Since `s+r<p`, the excess lies strictly between `bp` and `(b+1)p` and is strictly below `q`. Whenever `q` is prime these numbers therefore meet R2. For example, k=3, p=19, u=4, b=2 yields q=61 and excess=56. This gives n=9272. The accompanying table lists checked examples limited to k≤16. Its prime tests use deterministic trial division up to the square root. It is a finite calculation.

Pending upstream PR #190309 specializes to b=0 with the smaller prime and a floor partner. Pending #181558 imposes a tangent-line sieve with 4p+q fixed. In the positive even b family the excess exceeds the smaller prime, so interchanging the primes cannot turn it into a b=0 instance with excess below the original smaller prime. Prior work should be credited in any later use. Links are https://github.com/lefttosolve2/open-math-agents/pull/190309 and https://github.com/lefttosolve2/open-math-agents/pull/181558.

The remaining prime question is to put a prime among these explicit floor partners for arbitrarily large k. A count of the first primes p does not establish primality of q. No original theorem or prize is claimed.
