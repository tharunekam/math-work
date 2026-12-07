# Ninth-power bound from five large prime blocks

For $x>2^{2048}$ the existing block construction gives $m\ge12$. Each of the first five blocks begins at $2^a$ with $a\ge128$, so the Chebyshev and Abel estimate gives reciprocal prime mass $S\le49/50$.

Use even truncation orders $2,2,2,4,4$ followed by the original shifted orders $8,8,10,10,\ldots$. The second truncation in a large block is at least $99/200$. The fourth truncation bounds the survival probability from above. The third truncation bounds it from below and differs from the second by at most $S^3/6$. Consequently the fourth truncation exceeds $1/3$. Its excess over the fifth is at most $S^5/120$.

The sum of all relative errors is at most

$$
3\frac{(49/50)^3}{6(99/200)}
+2\frac{(49/50)^5}{40}
+2\frac{81}{256}\frac{(3/56)^2}{1-3/56}
=\frac{1832435401973543}{1836450000000000}<\frac{511}{512}.
$$

Lowering the two truncation orders at indices three and four saves $2/8+2/16=3/8$ from the scale exponent $13/6$. It becomes $43/24$. With both outer caps and the single extra prime, every modulus is bounded by $D$ with $D^{24}\le2^{110}x^{206}$.

For each integer $k\ge0$, multiply the comparison factors at $6k+5$ and $6k+7$. Their cube is at least $(6k+1)/(6k+7)$. The product telescopes. Including 2 and 3 exactly and completing the final pair gives $q^3\ge1/[27(x+5)]\ge1/(108x)$ for $x\ge2$. For $H=2^{16}x^9$ it follows that

$$
(Hq/512)^{24}\ge2^{168}x^{208}/108^8>2^{110}x^{206}\ge D^{24}.
$$

The strict sieve inequality gives $Y(x)<H$. On $2\le x\le2^{512}$ the fifteenth-power bound gives $2^{15}x^{15}\le2^{3087}x^9$. On $2^{512}<x\le2^{2048}$ the tenth-power bound gives $2^{14}x^{10}\le2^{2062}x^9$. Thus $2^{3087}x^9$ bounds all three regimes.

The accompanying integer audit checks the displayed constants and the finite exponent calculation for block counts 5 through 1536. The ordinary Lean sources implement local steps. A kernel verdict on the complete ninth-power statement remains pending.
