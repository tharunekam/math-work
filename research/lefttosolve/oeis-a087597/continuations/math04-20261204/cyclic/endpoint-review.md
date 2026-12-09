# Decimal endpoint restrictions for A087597

For an affine input index with reduced leading slope $a/c$, write $U=a^2/(2c^2)$. Assume $a,c>0$, $(a,c)=1$, $(c,10)=1$, and $c>1$. The decimal of $U$ is nonterminating. Let $V$ be its real adjacent-difference value, starting immediately after the highest significant digit. An affine output index with strictly positive slope requires $8V$ to be a nonzero rational square by leading-coefficient comparison. The same necessary endpoint condition applies whenever an output-discriminant polynomial square has positive leading coefficient $8V$.

## A congruence from extending the repetend to the left

The following calculation applies to any positive rational $U$ with nonterminating decimal. Let $h=\lfloor\log_{10}U\rfloor$, let $d$ be its leading decimal digit, and let $t=\min(v_2(U),v_5(U))$. Write divisibility by $10^s$ in the following local sense: both $v_2$ and $v_5$ are at least $s$, allowing negative $s$. Then
\[
   V+d10^h\quad\text{is divisible by }10^{t-1}.
\]

To prove this, first multiply $U$ by a sufficiently large even power of ten. This translates the decimal point, multiplies $V$ by the same power, increases $h,t$ equally and preserves whether $8V$ is a rational square. We may assume $t\ge1$ and $h\ge0$. The reduced denominator is now coprime to ten. Write $U=H+B/(10^L-1)$, where $H=\lfloor U\rfloor$ and the length-$L$ block $B$, padded on the left as needed, repeats after the decimal point. Set $E=B/(1-10^L)$. In both the 2-adic and 5-adic integers, $E$ is the leftward repetition of $B$. Since $H-E=U$, the bottom $t$ decimal digits of $H$, padded on the left with zeros, agree with those of $E$.

Let $W$ be the nonnegative integer whose digit at position $i\ge0$ is the absolute difference of digits $i+1$ and $i$ of $H$, retaining the edge from an artificial leading zero. Define $F$ by the same operation on the leftward periodic expansion of $E$. Its digits again repeat. Because the units digits of $H,E$ agree, the crossing edge at the decimal point of $U$ equals the wraparound edge of the cycle. Thus the purely periodic fractional differences of $U$ equal $-F$ as a rational number. Removing the artificial leading edge gives $V=W-F-d10^h$. The bottom $t-1$ digits of $W,F$ agree, which proves the congruence.

### Small normalized leading coefficient

If $t-1-h\ge5$, then $8V$ cannot be a rational square. Indeed write $V=10^h(-d+10^5 R)$, where $R$ is integral at 2 and 5. If $h$ is even, the factor $10^h$ is a rational square. The 2-adic valuation of $8(-d+10^5R)$ is odd unless $d\in\{2,6,8\}$. For these three digits the 2-adic unit is, respectively, $3\bmod4$, $5\bmod8$, and $3\bmod4$. None is a square unit. If $h$ is odd, the 5-adic valuation is odd unless $d=5$. In that last case the square class is that of $80(-5+10^5 R)$, whose 2-adic unit is $3\bmod4$.

Equivalently the hypothesis is $U/10^t<10^{-5}$. In particular, $a=1$ and every $c\ge708$ coprime to ten fail the endpoint test. Here $t=-1$ and $U/10^t=5/c^2$. More generally every fixed nonzero numerator excludes all sufficiently large reduced denominators coprime to ten. This is uniform in the period length.

### A large normalized leading coefficient

Suppose $h\ge t$, or $U/10^t\ge1$. Use the same rescaling and write $H_i,E_i$ for the digits at position $i$. If $t=v_2(U)<v_5(U)$, then $H_t-E_t$ is odd. At position $t-1$ the differences in $W$ and $F$ have opposite parity, since they compare these digits with the same preceding digit $H_{t-1}=E_{t-1}$. As the lower digits agree, $v_2(W-F)=t-1$. The artificial leading edge has position $h\ge t$, so $v_2(8V)=t+2$. For $U=a^2/(2c^2)$, $v_2(U)=2v_2(a)-1$ is odd. This rules out a square.

If $t=v_5(U)<v_2(U)$, the two differing digits $H_t,E_t$ have equal parity and are unequal modulo 5. Their absolute differences from the common lower neighbor have equal parity. Distinct such differences cannot be equal modulo 5, since their difference is even and has magnitude at most 9. Consequently $v_5(8V)=t-1$ unless $H_t+E_t=2H_{t-1}$. Here $t=2v_5(a)$ is even, so this exact midpoint reflection is necessary for a square. These alternatives leave intermediate normalized sizes and reflected endpoints open.

## Two reduced denominators beyond W07's complete scan

The cycle probe checks reduced slope denominators 759 and 1461. Their factorizations are $3\cdot 11\cdot23$ and $3\cdot487$. For each, it enumerates every distinct post-tenths remainder $5a^2\bmod c^2$ with $(a,c)=1$, then performs decimal long division once per relevant rotation orbit. If $N$ is the full cyclic difference word of length $L$, its prime-to-ten denominator is $(10^L-1)/\gcd(N,10^L-1)$. Rotation and padding to the full period preserve this denominator. W07 proved it must be square for a positive square endpoint. The script uses integer square roots and checks that every eligible remainder was covered.

| $c$ | Eligible remainders | Rotation orbits | Period $L$ | Square denominators |
|---:|---:|---:|---:|---:|
| 759 | 41,745 | 165 | 506 | 0 |
| 1461 | 355,023 | 1,461 | 486 | 0 |

These two computations cover all reduced numerators for those exact denominators. The independent decimal spot-check program also tested the congruence on 63 rational endpoints. The proof of the congruence is given above. No Lean compilation, official acceptance or full infinitude proof is claimed. [Cycle program](cyclic_probe.py) · [Cycle output](cyclic-probe.json) · [Congruence check](endpoint_congruence.py) · [Check output](endpoint-congruence-check.json)

W07's earlier real-endpoint and cyclic-denominator arguments supply the underlying necessary square criterion. The four cited write-ups and one script were retrieved from math-work commit `783255999afc09868a0e687579502875fe27ae01` and checked against the pinned manifest. [W07 endpoint results](pinned-w07/endpoints/endpoint-results.md) · [W07 independent review](pinned-w07/review/endpoint-and-width-audit.md)
