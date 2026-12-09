# Powers of five at level 24

Assume the repeated-53 unitary-perfect hypotheses, $v_2(n)\equiv2\pmod4$, and $v_{53}(n)=2^{24}t$ for odd $t$. Suppose $9\cdot5^s\mid t$. For $e=0,\ldots,s$ take the three cyclotomic components with indices $5^e,3\cdot5^e,9\cdot5^e$, normalizing the index-one component by division by two. Consider every prime of these components whose residue modulo 19 differs from one. If all those primes have fifteen successive prime halves, then $n$ has at least $16L_s$ distinct odd prime divisors outside $\{3,5,53\}$ and

$$v_2(n)\ \ge\ 16L_s+6,\qquad
L_s=18+180\lfloor s/6\rfloor + T_{s\bmod6}.$$

| $s\bmod6$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $T_{s\bmod6}$ | 0 | 36 | 54 | 90 | 126 | 162 |

In particular, if $45\mid t$, either some such seed has a composite among its first fifteen halves, or $v_2(n)\ge870$. If $9\cdot5^6\mid t$, the corresponding threshold is $3174$. The finiteness question remains open.

## Proof

Write $X=53^{2^{24}}$, so $X\equiv4\pmod{19}$. The three normalized components at $e=0$ have residues $(12,13,5)$. Their discrete logarithms to the base 10 are $(3,13,2)$, giving the initial cost 18. At $e>0$, put $Y=X^{5^{e-1}}$. The residue $Y$ runs through the cycle $4,17,6,5,9,16$ as $e$ increases. The [three-component count](README.md) gives successive sums of base-10 logarithms $36,18,36,36,36,18$. After each six exponents the cycle repeats, having contributed 180.

A seed surviving the fifteen halvings is congruent to 1 or 10 modulo 19. Because the primary half $R$ is squarefree, ordinary integer discrete logarithms give lower bounds on the numbers of distinct residue-10 seeds in their separate components. The sixteen vertices above each of these seeds are distinct across all seeds. At unequal depths their residues differ. At equal depths the affine identity recovers the unique starting prime from the common vertex. All vertices exceed 53 here, because a seed is one modulo $2^{25}$ and at most fifteen exact halves were taken. Thus there are at least $16L_s$ distinct ordinary odd primes outside $\{3,5,53\}$. Their components contribute at least $16L_s$ to $v_2(2n)$, and the components for 3, 5 and 53 contribute at least four more. Rounding $v_2(n)\ge16L_s+3$ up to the next integer congruent to 2 modulo 4 gives the displayed bound.

The integer polynomials at indices 5, 15 and 45, and the normalized factors at indices 1, 3 and 9, satisfy the full factorization of $(X^{45}+1)/2$. The general count uses the cyclotomic factorization of $(X^t+1)/2$ for odd $t$ and disjointness of the factors of this squarefree number.
