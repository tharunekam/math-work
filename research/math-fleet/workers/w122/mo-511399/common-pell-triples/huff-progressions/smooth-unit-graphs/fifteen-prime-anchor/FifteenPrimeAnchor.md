# All third coefficients with an anchored fifteen-prime input

Let $P=\{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47\}$. Call a positive input $x$ supported when every prime factor of $(1+x)(1+2x)$ belongs to $P$.

For a positive integer $c>2$, suppose that
$$
(1+x)(1+2x)(1+cx)
$$
is a square at $x=1$ and at two further distinct supported positive inputs. Then $c$ belongs to $\{23,53,149\}$. The complete supported input lists for these three coefficients are as follows.

| Coefficients | Every supported positive input |
| --- | --- |
| $(1,2,23)$ | $1,10,840$ |
| $(1,2,53)$ | $1,8,12,25,840$ |
| $(1,2,149)$ | $1,3,73,924$ |

All coefficient and input heights are unrestricted in this statement. Consequently, this anchored family has at most five supported inputs. The five inputs at $c=53$ are an existing positive control.

## Complete height source

The source is Rafael von Känel and Benjamin Matschke's complete positive primitive fifteen-prime list of $u+v=w$. It contains $839,638$ symmetry-normalized triples. The pinned author file, whose header explicitly states completeness and the Creative Commons 3.0 BY-NC license, has Git blob SHA1 535aa15dc5a0d7c32c5d2adbb62d920546fb7357. [Author source](https://github.com/bmatschke/solving-classical-diophantine-equations/blob/97034f286c52b8e64f82bf00816a561aa01e26cd/s-unit-equation/solutions_2_3_5_7_11_13_17_19_23_29_31_37_41_43_47.txt)

A supported $x$ gives
$$
1+(1+2x)=2(1+x).
$$
Its primitive author row is $(1,1+2x,2+2x)$. Conversely every author row $(1,b,b+1)$ with odd $b>1$ gives the supported positive integer $x=(b-1)/2$. Thus the complete supported height list consists of exactly $757$ integers. Its largest member, $554,748,361,562$, is a consequence of the complete source list.

The author file was read in full. The normalized two-column text has $12,053,521$ bytes and SHA256 ae3356f30b50992883de2b3d5c6ac27272a14ae12719361adbd9ffb50c25af96. All rows were checked for positivity, the sum identity and uniqueness. The fixed-pair height extraction was independently repeated from those rows.

## Exact three-input systems

For each supported height $h$, put
$$
d_h=\operatorname{sf}((1+h)(1+2h)).
$$
The square condition is equivalent to
$$
1+hc=d_h y_h^2,\qquad y_h\in\mathbb Z.
$$
Every configuration in the theorem contains one of the $\binom{756}{2}=285,390$ triples of heights anchored at $h=1$. A simultaneous residue sieve over the $23$ recorded moduli leaves exactly $261$ triples. Every surviving triple is retained with its exact multipliers.

For $239$ triples the three square classes $[h\,d_h]$ are distinct. Their three pair fields are distinct nonsplit quadratic fields. The unchanged balanced generalized-Pell enumerator and first-exponent sieve close these systems at all coefficient heights using the existing Matveev bound, with its cubic-bound option disabled.

For the remaining $22$ triples, two classes agree. Let their heights be $r,s$. Every solution then gives integers
$$
U=2rs\,c+r+s,\qquad V^2=4rs(1+rc)(1+sc)
$$
satisfying
$$
U^2-V^2=(r-s)^2.
$$
Because $c,r,s$ are positive, $U>V\ge0$. Hence $U-V$ and $U+V$ run through positive divisor pairs of $(r-s)^2$. The checker enumerates all pairs, recovers $c$, and tests all three original equations.

Across all $261$ systems the only coefficients exceeding two are $23,53,149$. Each is then projected against the complete $757$-height list, producing the table in the theorem. An independent review checked both the source equivalence and the anchored-pair coverage.

## Verification

The full height list, modular exclusion counts, selected triples, exact generalized-Pell receipts and final projections are in [fifteen-prime-anchor-certificate.json](fifteen-prime-anchor-certificate.json).

The standalone arithmetic verifier reconstructs all $285,390$ height pairs and all $261$ surviving systems. Its modular masks use BigInt arithmetic independently of the original small-residue implementation. It then reruns every complete norm calculation and compares the full recorded counters, bound, modulus, surviving signed indices and coefficient lists. [verify-fifteen-anchor.mjs](verify-fifteen-anchor.mjs)

The source-and-arithmetic entrypoint validates the author's Git blob, normalized source checksum, all primitive source identities and prime support, and the complete height extraction before invoking the arithmetic verifier. A local copy of the author file can be supplied with its source option. [replay-fifteen-anchor.py](replay-fifteen-anchor.py)

The complete arithmetic was computed in V8 while the native runtime was offline. The shipped arithmetic verifier has a fresh V8 replay recorded with this packet. Its Node command-line entrypoint and the source-and-arithmetic Python entrypoint await native recovery.
