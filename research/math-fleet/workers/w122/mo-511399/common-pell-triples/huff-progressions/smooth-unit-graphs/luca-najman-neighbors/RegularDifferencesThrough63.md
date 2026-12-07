# Supported regular inputs for all coefficient differences through 63

Write $z=a(1+bx)/(b-a)$ for positive integers $a<b$ and $x$. Say that $x$ is supported if all prime divisors of the reduced numerators and denominators of $z$ and $1+z$ are at most 47. Suppose $1\leq b-a\leq63$, the regular input $(c-a-b)/(ab)$ is supported and positive integral, and four distinct supported positive inputs make $(1+ax)(1+bx)(1+cx)$ square. Then the table gives every possible $c$ for its first pair, with no upper bound on $a,b,c$.

| First pair | All possible third coefficients |
| --- | --- |
| $(1,2)$ | 53, 149, 211, 73187 |
| $(1,3)$ | 190, 406 |
| $(1,4)$ | 433, 5221 |
| $(1,5)$ | 26, 1481 |
| $(1,6)$ | 595 |
| $(1,7)$ | 22 |
| $(1,8)$ | 161, 721 |
| $(1,10)$ | 171, 1891, 18501 |
| $(1,41)$ | 165 |
| $(1,55)$ | 276 |
| $(1,56)$ | 6721 |
| $(2,6)$ | 812 |
| $(2,7)$ | 121 |
| $(2,20)$ | 342 |
| $(8,19)$ | 18419 |

Only $(1,2,53)$ has five supported inputs. At unrestricted positive heights, $(1,5,26)$ and $(1,55,276)$ also have five. The other 21 models have exactly four. Thus any six-input witness under these gap and regular-input hypotheses has **at least three distinct input ratios requiring a prime greater than 47**.

Let $\Delta=b-a$ and write $z=p/q$ in lowest terms. Since $a(1+bx)-(b-a)=(ax-1)b+2a>0$, one has $p>q$. Therefore $q$ is the smaller summand of the primitive positive $S$-unit triple $(q,p,p+q)$, and $q\mid\Delta$. The previously verified 24,391 author rows for smaller summand at most 63 cover every possible ratio. This finite table is due to Rafael von Känel and Benjamin Matschke. [Source and extraction](../fifteen-prime-anchor/SmallPair47Anchor.md)

Put $M=\Delta p/q$. Necessarily $a\mid M$, $b=a+\Delta$, and $x=(M/a-1)/b$ is positive integral. Conversely, the verifier reconstructs both identities $M=a(1+bx)$ and $M+\Delta=b(1+ax)$. It enumerates all divisors of $M$ using primes through 61, so the primes of $\Delta$ are included even if they exceed 47. For each surviving height $h$ it computes the squarefree part $d_h$ of $(1+ah)(1+bh)$. When $h$ is the supported regular input, $c=a+b+abh$. A further supported input $x$ works precisely when $1+cx=d_xy^2$ has an integral solution. There are 13,976,385 candidate divisors and 17,976 first pairs with 173,907 positive height occurrences. The regular search makes 18,042,377 comparisons. The full original positive lists come from the effective norm cover on each primitively normalized model. When the coefficient gcd is $g$, retain the normalized inputs divisible by $g$ and divide each by $g$.

## Three supported inputs for the pair $(1,2)$

For $2<c\leq10^{14}$, exactly 19 coefficients give three or more inputs for which $(1+x)(1+2x)$ is supported on the primes through 47:
$$23,\ 53,\ 145,\ 149,\ 187,\ 211,\ 287,\ 1129,\ 1887,\ 3061,\ 4187,\ 7957,\ 13301,\ 19229,\ 28901,\ 73187,\ 348727,\ 542089,\ 1217711.$$
Every positive input on all 19 curves is classified by the accompanying 132 square-class computations. Twelve have exactly three positive inputs, six have exactly four, and only $c=53$ has five. In particular a six-input witness on $(1,2,c)$ in this coefficient range requires **at least four distinct inputs $x$ for which $1+x$ or $1+2x$ has a prime divisor at least 53**. For instance the fourth unrestricted inputs at $c=542089$ and $1217711$ are $271043$ and $608854$.

Use the complete 757-height list from the previous table. For each height solve $d_h y^2\equiv1\bmod h$ in all residue classes by the Chinese remainder theorem. Since $d_h$ times the stored square is $(1+h)(1+2h)\equiv1\bmod h$, multiplying a fixed solution by the complete set of square roots of unity gives every solution, including at powers of two. Enumerate the progression through $d_h y^2\leq1+ch$ for the largest allowed coefficient. Setting aside the two most frequent progressions leaves at least one enumerated event for every coefficient having three supported inputs. The remaining checks use the original integer equations. The first stage through $10^{12}$ generated 5,185,979 events. The extension generated 46,672,873 further events. All 19 coefficients occur in the first stage.

Run **node verify-regular-63-and-three.mjs** in this directory. It regenerates both coefficient searches and independently solves each listed positive model at every input height using the existing Pell verifier.
