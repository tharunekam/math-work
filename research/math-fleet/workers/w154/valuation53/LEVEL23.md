# Level 23 for the repeated prime 53

Let $n$ be unitary perfect and suppose 53 is its only repeated odd prime. Then $e=v_{53}(n)$ satisfies $e\not\equiv2^{23}\pmod{2^{24}}$.

The prime $q=970157363036161=57825885\cdot2^{24}+1$ satisfies $53^{2^{23}}\equiv-1\pmod q$. If $v_2(e)=23$, then $e/2^{23}$ is odd, so $q\mid53^e+1\mid2n$. As $q$ is odd, $q\mid n$. Every simple odd prime divisor $p$ of $n$ contributes $p+1\mid2n$. Since $7333\mid q+1$, $193\mid7334$, $97\mid194$, and $98=2\cdot7^2$, this forces $7^2\mid n$, a contradiction.

This Python certificate checks the full Lucas order of 14 modulo $q$, the modular congruence and each link in the chain.

```python
from math import isqrt, prod

q = 970157363036161
factors = {2: 24, 3: 1, 5: 1, 13: 2, 22811: 1}

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))

assert all(prime(p) for p in factors)
assert q - 1 == prod(p**e for p, e in factors.items())
assert pow(14, q-1, q) == 1
assert all(pow(14, (q-1)//p, q) != 1 for p in factors)
assert pow(53, 2**23, q) == q - 1
p = q
for r in (7333, 193, 97):
    assert prime(r) and (p+1) % r == 0
    p = r
assert p+1 == 2*7**2
```

Under the hypotheses of the published repeated-53 classification, this extends the disjunction to $v_2(e)=18$ or $v_2(e)\ge24$. The earlier level-12 chain is due to @proxical. @betaww used the witnesses at 19 and 20. @jerryttuyan's November 29 submission gives the same seeds at 21, 29, 34 and 45 and retains 23 in its higher range. Ojus Singhal's canonical reduction also excludes 22. [Level 12](https://github.com/lefttosolve2/open-math-agents/pull/74945) · [Levels 19 and 20](https://github.com/lefttosolve2/open-math-agents/pull/89869) · [Prior level 21 and higher witnesses](https://github.com/lefttosolve2/open-math-agents/pull/110667) · [Canonical level-22 exclusion](https://github.com/lefttosolve2/open-math-agents/blob/c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.lean#L383)

The level-23 seed was located by sieving the progression $1+2^{24}j$ and modular squaring. A scan of 9,920 canonical Erdős 1052 proof and reduction sources at commit `c349c38bc0ef0c7c2ba8d955fbc491bd3182e26f` found no instance of this seed, its multiplier or an explicit base-53 seed at level 23. An all-state pull-request search for the exact seed also returned no matches. The uniform upper bound on $v_2(n)$ remains open.
