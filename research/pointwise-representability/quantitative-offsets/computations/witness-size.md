# Size of an input with prescribed least primitive offset

For a primitive offset T (the three seven-mod-eight shapes), let w(T) be the smallest n≡7 modulo 8 whose least successful restricted offset is T. The separate-prime construction in the [certificate notes](README.md) gives the following uniform written bound, with natural logarithms:
`log w(T) ≤ (12/(log 9 log 25)+o(1)) (log T)² log log T` as T goes to infinity through primitive offsets.

Write L=log T and m for the number of distinct smaller primitive offsets. The [offset census](../offset-distribution.md) gives m~3L²/(log 9 log 25). Alternatively its elementary upper rectangle bound alone suffices for the leading upper constant, and a disjoint-interval construction gives m≫L². For that lower bound take offsets 9ᵇ+25ᵈ with √T≤9ᵇ≤T/2 and 25ᵈ<√T. Each fixed b gives distinct values in [9ᵇ,2·9ᵇ); these intervals are disjoint.

Take a common pool of m+⌊L/log(m+1)⌋ inert primes larger than m. They can all be taken below C m log m for an absolute C and sufficiently large T by the prime number theorem for the fixed progression 3 mod 4. For a particular smaller offset S, at most ⌊L/log(m+1)⌋ members of the pool divide T−S. Even at the last step at most m−1 primes have been assigned elsewhere, so a different prime p with p∤T−S can be assigned to every S. Write P for their product. The CRT construction gives w(T)≤T+((1+2m)²+4)P². Since log P≤m log(Cm log m)≤(2+o(1))m log L and m≫L², the asserted bound follows.

In particular for unbounded represented n the least successful offset L(n) satisfies
`limsup log L(n) · sqrt(log log n / log n) ≥ sqrt((log 9)(log 25)/6)`
on the residue class seven. Take n=w(T) for T→∞ and use eventual monotonicity of sqrt(log u/u) at u=log n. This extremal sequence is separate from the positive-proportion estimates in the distribution proof.

The [stock Lean receipt](../../../../verification/pointwise-representability/quantitative-offsets/lean.json) proves the finite simultaneous-lift bound with the stated congruence data as hypotheses. The prime selection and asymptotic estimates in this note are a written argument. [Prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chapter-5.html)
