# A proposed nineteenth-power Jacobsthal bound

The calculation gives the proposed statement

```lean
∀ x : ℕ, 2 ≤ x → Erdos687.Y x ≤ 2 ^ 18 * x ^ 19
```

The exact arithmetic replay passes. The new uniform shell, density, paired-order and modulus lemmas still require Lean proofs. This result remains research while the registered canonical proof checks and publisher entries proceed.

## Reciprocal mass of each block

The accepted dyadic estimate bounds the reciprocal prime mass between $2^i$ and $2^{i+1}$ by $2/i$ for positive $i$. If $a=2^r≥8$, write $a=8b$. Split the shell indices from $a$ through $2a-1$ into the eight integer ranges from $jb$ through $(j+1)b-1$, for $8≤j≤15$. Each range has $b$ terms, each at most $2/(jb)$, so its total is at most $2/j$.

The resulting bound is

$$
2\sum_{j=8}^{15}\frac1j=\frac{52279}{36036}<\frac32.
$$

The exact finite prime sets for $a=1,2,4$ also have reciprocal mass below $3/2$. The replay records every prime and the reduced rational mass.

## A seventh of the product density

For $0≤v≤1/5$,

$$
(1-v)(1+5v/4)-1=v(1-5v)/4≥0.
$$

For a block of primes at least five with total reciprocal mass at most $3/2$, the tilted product is at most $\exp(15/8)$. The pinned bound on $\exp(1)$ gives $\exp(1)≤11/4$. The exact integer comparison

$$
11^{15}=4177248169415651
≤7^8 4^{15}=6189907940737024
$$

therefore yields $\exp(15/8)≤7$. Multiplying the individual inequalities gives the original product density at least $1/7$. The block containing the prime three is handled directly and has density at least $2/3$.

## Paired truncation orders

Choose the even truncation order $2k_j$, where

$$
k_j=2+\lfloor j/2\rfloor.
$$

The first omitted rank is $r_j=5+2\lfloor j/2\rfloor$. The accepted factorial moment argument bounds the relative upper-minus-lower error at index $j$ by

$$
\frac{567}{1280}\left(\frac3{56}\right)^{\lfloor j/2\rfloor}.
$$

The index-zero coefficient is $7(3/2)^5/5!=567/1280$. Each increment in $\lfloor j/2\rfloor$ adds two factorial factors whose product is at least $6·7=42$, while the numerator gains a factor $9/4$. Their ratio is at most $3/56$.

Each geometric term appears twice, giving the total error bound

$$
2\frac{567}{1280}\frac1{1-3/56}
=\frac{3969}{4240}
<\frac{15}{16}.
$$

The strict margin is $3/2120$. Hence at least one sixteenth of the full positive product density survives.

## Modulus bound

For $x≥2$, set

$$
m=\lfloor\log_2(\lfloor\log_2 x\rfloor+1)\rfloor+1,
\qquad B=2^{2^m}.
$$

Then $m≥2$, $B≤(2x)^2$, and the top of the second block is $2^{2^{m-1}}≤2x$. Cap the first block by $x$ and the second by $2x$. Both have omitted rank five.

For $j≥2$, the rank is at most $5+j$. The exact finite identity

$$
\sum_{j<m}(5+j)2^{m-j}+2(m+6)=12·2^m
$$

implies

$$
\sum_{2≤j<m}(5+j)2^{m-j}≤4·2^m.
$$

The accepted accumulated-modulus argument therefore bounds every generated squarefree divisor by

$$
D≤2x^5(2x)^5B^4.
$$

The leading factor two accounts for the prime two handled exactly by the initial sieve state.

Apply the existing block-fraction interval theorem with denominator sixteen and interval length $H=16xD+1$. It yields

$$
Y(x)≤16xD≤2^{18}x^{19}.
$$

## Reproduction and remaining formal work

Run the companion JavaScript verifier under a standard ECMAScript engine. It uses BigInt rational arithmetic, enumerates the three finite prime sets, checks the exponential comparison, and replays 129 factorial instances, 129 weighted finite-sum identities and 4095 cutoff instances.

The finite replay supports the hand derivation. The universal induction steps, finite prime calculations and composition with the accepted block-sieve API still need actual Lean acceptance. The current registered twenty-seven-module polynomial replay continues independently.
