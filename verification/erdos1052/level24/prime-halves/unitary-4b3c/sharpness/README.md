# Sharpness of the eight-step prime-half bound

Start a chain at $p$ and write $h_0=p$, $h_{i+1}=(h_i+1)/2$ using integer division. The prime-half theorem assumes that $p>5$ is an ordinary prime dividing $n$, $p\ne53$, $p\bmod11\ne1$, and $11\nmid n$. Its closure hypothesis requires $(q+1)/2\mid n$ for every prime $q>5$ other than 53 dividing $n$.

The examples below have prime $h_0,\dots,h_7$ and composite $h_8$. Thus eight is the least possible universal bound under these hypotheses.

| Seed $p$ | $v_2(p-1)$ | Eighth half | Factorization |
|---:|---:|---:|---|
| 3739616239807365121 | 25 | 14607875936747521 | $37\cdot421\cdot2543\cdot368771111$ |
| 12731456747521 | 11 | 49732252921 | $13\cdot103\cdot37141339$ |

Both seeds are 6 modulo 11. The first satisfies the full stride $2^{25}\mid p-1$ of the level-24 argument.

For each seed construct the least closed multiple $M$ by taking the least common multiple of $p$ and the halves of all ordinary primes reached recursively from $p$. The support is finite because an ordinary successor prime is strictly smaller than its source. The first $M$ has 23 distinct prime factors, $v_2(M)=4$ and $v_3(M)=3$. Its odd part outside 53 therefore need not be squarefree.

For the second seed the least closed multiple is
$$M=299440540280565997704645697525084573277572823774830781644871144582737507362409614520574053340941051770442048884135509880.$$
It has 20 distinct prime factors, $v_2(M)=3$, and squarefree odd part including 53. Take $n=8\cdot53\cdot M$, or explicitly
$$n=126962789078959983026769775750635859069690877280528251417425365303080703121661676556723398616559005950667428726873456189120.$$
It has precisely one repeated odd prime, namely 53, and $v_2(n)=6\equiv2\pmod4$. The support is unchanged, so all required halves still divide $n$. The second example therefore retains sharpness after both the unique-repeated-53 condition and the binary valuation congruence are imposed. The verified properties concern the arithmetic closure theorem. For example, in this second $n$ the binary prime-power component would be $1+2^6=65$, and the ordinary component of 79 would be 80. Both supply 5 although $5^2\nmid n$, so this $n$ fails the unitary product identity.

## Exact verification

Run the standard-library verifier from this directory.

~~~sh
python -I verify.py
~~~

The certificate lists the complete factorization of each half, the factorization of each $M$, and recursive full-factorization Lucas certificates for its prime support. For a certified integer $t>2$, the verifier checks that the supplied prime powers multiply to $t-1$, $a^{t-1}\equiv1\pmod t$, and $\gcd(a^{(t-1)/\ell}-1,t)=1$ for every prime $\ell\mid t-1$. Therefore modulo every prime divisor of $t$ the order of $a$ is $t-1$. Such a divisor is at least $t$, proving $t$ prime. The recursion ends at 2. After checking primality, the verifier walks the entire successor graph, checks each edge factorization, and recomputes the least common multiple and the absence of 11. No search engine or probable-prime routine is used for verification.


## Pinned Lean and kernel replay

[PrimeHalfSharpness.lean](../../../../../../lemmas/PrimeHalfSharpness.lean) proves `example1` and `example2` using the exact elementary primality and half iteration of the claimed theorem. Each is a `Sharp` structure containing closure for every ordinary prime divisor of the displayed number, primality at depths zero through seven, and divisibility and compositeness of the eighth half. The second support is that of the augmented number n. The additional theorems `repeated53_example2` and `exact_binary_example2` give the unique repeated odd prime and exact exponent six at 2. For any desired exponent E ≥ 2, multiplying this n by 53^(E−2) preserves its prime support, ordinary half divisibilities, and binary exponent.

The source reuses the branch's pure-Init Lucas criterion and its proved binary modular exponentiation, changing the exponent bound from 40 to 64 bits. Pinned native Lean 4.33.1 compiled the complete file, and a separate leanchecker replay accepted its object. The two witnesses and the unique-53 theorem use propext, Classical.choice and Quot.sound. The three numerical stride or valuation theorems use propext. The exact commands, source hashes, outputs, axiom reports and compiled object digest are in `pinned-receipt.json`.
