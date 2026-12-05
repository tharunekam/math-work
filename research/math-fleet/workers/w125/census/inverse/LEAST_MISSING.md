# The least missing triangular output index is 7

Write $T(n)=n(n+1)/2$, and let $D$ concatenate absolute differences of consecutive decimal digits, with $D=0$ on one-digit inputs. **No nonnegative integer $n$ satisfies $D(T(n))=T(7)=28$. Every $T(j)$ with $0\le j<7$ does occur.**

Suppose $D(x)=28$. The two lowest adjacent differences are 8 and 2, in that order from the right, and all earlier adjacent digits agree. For the final step of size 8 the two input digits are $0,8$ or $1,9$, in either order. The previous digit must differ from the penultimate digit by 2. Thus the only possible words for $x$, with $h\ge1$ copies of the leading digit, are
$$2^{[h]}08,\qquad 3^{[h]}19,\qquad 6^{[h]}80,\qquad 7^{[h]}91.$$
The first lies in residue 8 modulo 25, the second in residue 4 modulo 5, and the third in residue 2 modulo 3. None is triangular. The third residue follows by summing digits; the excluded residues can each be checked on $T(0),\ldots,T(2m-1)$ modulo $m$, since $T(n+2m)-T(n)$ is a multiple of $m$.

For the last word put $k=h+2$ and $x=700(10^h-1)/9+91$. If $x=T(n)$, the odd positive integer $z=3(2n+1)$ satisfies
$$z^2=72x+9=56\cdot10^k+31^2,\qquad
(z-31)(z+31)=(56\cdot2^k)5^k.$$
Both factors are positive. They differ by 62, so at most one is divisible by 5. Consequently one is divisible by $5^k$ and $z+31\ge5^k$.

For $k\ge5$ we have $56\cdot2^k+62<5^k$. It holds at $k=5$, and increasing $k$ multiplies its left side by less than 2 while multiplying the right side by 5. Therefore $z-31=(z+31)-62>56\cdot2^k$. Multiplying the two factor inequalities contradicts their exact product. For $k=3,4$, the input words are 791 and 7791. They lie strictly between $T(39),T(40)$ and $T(124),T(125)$ respectively.

| $j$ | $T(j)$ | Witness $n$ | $T(n)$ |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 1 | 4 | 10 |
| 2 | 3 | 8 | 36 |
| 3 | 6 | 7 | 28 |
| 4 | 10 | 66 | 2211 |
| 5 | 15 | 14 | 105 |
| 6 | 21 | 30 | 465 |

Directly taking adjacent digit differences of the last column gives the second column. The index 7 is consequently the first failure in the actual image of all triangular inputs.

This is an elementary proof of the first omitted output found in the [W125 all-length inverse census](https://github.com/tharunekam/math-work/tree/dab6b68e21567208944cda8297f3744d02062b60/research/math-fleet/workers/w125/census/inverse). The original census supplied its digit-word families and the verified smaller outputs. The factorization above proves the omission directly for arbitrary input length.

## Lean verification

[LeastMissing.lean](LeastMissing.lean) proves the four-family reduction, the exclusion for every nonnegative input index, and the explicit witnesses for all smaller output indices. It uses the existing W125 decimal function and triangular-number definition from [TerminalDigits.lean](../../growth/repdigit-indices/TerminalDigits.lean). The dependency and the proof were rebuilt in a clean directory using Lean 4.33.1 with warnings treated as errors. Both builds exited zero. All three global theorems use `propext`, `Classical.choice`, and `Quot.sound`. The [compiler receipt](LEAST_MISSING_KERNEL.json) contains the two commands, source digests, and exact axiom output.
