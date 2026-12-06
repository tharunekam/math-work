# All adjacent triples through exponent 100,000,000

For every three-element set $T$ of positive exponents containing a consecutive pair, with $\max T\le100{,}000{,}000$, and **every finite ordinary support of odd size**, $W_1(S)\ne W_3(T)$. The ordinary exponents and cardinality have no imposed cap. In registered indices the largest exceptional index is at most $99{,}999{,}999$. This uses exact modular computations on just 26 ordinary prefixes. The two previously proved unrestricted-cardinality-order results cover the other cases. The general adjacent-support theorem remains open.

If $|S|=c$ then $W_1(S)\ge 2^{c(c+1)/2}$. For a triple $T$,
$$
 W_3(T)\le60\,2^{\sum T}\prod_{i\in T}(1+2^{-i})<2^{\sum T+8}.
$$
Consequently if the remote exponent $h$ in either triple shape below is at most $100{,}000$, a collision would have $c\le1001$. That is already excluded at all heights by [Cardinality1001.md](../leading-term/Cardinality1001.md). For any triple with largest exponent at most one hundred million a collision would have $c<25{,}000$. Therefore all minima at least 14 are covered by [WeightedSeparation14.md](../leading-term/WeightedSeparation14.md). The remaining minimum exponents are exactly $1,\ldots,13$. The original weighted-subset representation is due to @RoaringRagnar; @kamijyojapan introduced the registered adjacent-support reduction and @YizhiJiao proved the earlier linear range for low adjacent pairs. [Earlier triple theorem and attribution](../one-gap-triples/OneGapTriple.md)

## Two target polynomials

Put $M=2^a$ for the least exponent $a$ and $H=2^h$.

| Exceptional support | Constant term $N_0$ | Positive coefficients of $H,H^2$ |
|---|---:|---|
| $\{a,a+1,h\}$ | $1+9M+24M^2$ | $3+36M+120M^2$ |
| $\{a,h,h+1\}$ | $1+3M$ | $9+36M,\ 24+120M$ |

Let $r$ be the polynomial degree and $L$ the ceiling of the binary logarithm of the sum of **all** coefficients, including $N_0$. Then $W_3(T)\le2^{rh+L}$ and $W_3(T)\equiv N_0\bmod 2^h$.

For each row the receipt gives a finite ordinary prefix $P$ as a hexadecimal bit mask, with bit $e$ standing for the exponent $e$. It proves
$$
 W_1(P)\equiv N_0\pmod{2^{1+\max P}},\qquad
 \max P<100{,}000,\qquad
 \sum P>r\cdot100{,}000{,}000+L.
$$
For $h>100{,}000$, equality of the two full moments would force $S$ to have exactly $P$ below the recorded precision. Indeed, for any two finite ordinary supports the first differing exponent $e$ changes their moments by an odd multiple of $2^e$ modulo $2^{e+1}$. Adding $2^e$ changes the moment by $2^eW_2(\text{prefix})$, an odd multiple; all higher insertions vanish at this precision. Thus $W_1(S)\ge2^{\sum P}>W_3(T)$. The smallest certified upper endpoint across the 26 rows is $100{,}000{,}064$. The largest bit used is 28,480.

The same masks apply beyond triples: fix any recorded low base and add any number of exceptional marks above 28,480. If $\sum T+1+\lceil\log_2((|T|+2)!)\rceil<\sum P$, that whole configuration is excluded for every finite ordinary support, since it has the same residue and the same full-product lower bound on $W_1(S)$.

## Independent integer verification

The generator uses elementary symmetric sums and inserts the next ordinary mark from the valuation of the outstanding residue. Its degree truncation is valid because any $j$ distinct positive exponents sum to at least $j(j+1)/2$.

The independent verifier reads the bit masks and recomputes $W_1(P)$ using Newton’s identities. At precision $\ell=1+\max P$ let $s_t=\sum_{e\in P}2^{te}$ and $\Gamma_j=j!\, e_j(2^P)$, where $e_j$ is the elementary symmetric polynomial on the listed weights. Then
$$
 \Gamma_0=1,\qquad
 \Gamma_j=\sum_{t=1}^j(-1)^{t-1}\frac{(j-1)!}{(j-t)!}s_t\Gamma_{j-t}.
$$
All quantities are computed in $\mathbb Z/2^\ell\mathbb Z$ with integer operations. The verifier stops at the first degree for which the sum of the smallest exponents reaches $\ell$, checks $\sum_j\Gamma_j$ against the original $N_0$, and independently reconstructs the target polynomial, cost, exponent sum, maximal exponent and interval endpoint for every required minimum and shape. This finite result is an arithmetic replay and uses the earlier cited cardinality and minimum-exponent theorems.

Run `node verify-triple-window.cjs` beside [triple-window-masks.json](triple-window-masks.json). The entire mask file can be regenerated with `node generate-triple-window.cjs`. [Independent verifier](verify-triple-window.cjs) · [Mask generator](generate-triple-window.cjs)

## Sparsity beyond the computed interval

For arbitrary largest exponent $X$, at most $O(\sqrt X)$ adjacent triples through $X$ can collide with any finite odd ordinary support. Both previously proved high-word bounds imply $a=O(\sqrt h)$ for every possible collision of either shape. In the first shape one also uses @YizhiJiao’s earlier exclusion of $h\le5a+7$ to enter the high-word estimate. [Low adjacent pair](../adjacent-pair-high-word/HighWordBound.md) · [High adjacent pair](../terminal-adjacent-high-word/TerminalPairBound.md)

On a dyadic shell $H_0\le h<2H_0$ only $O(\sqrt{H_0})$ minima $a$ remain. For each of those minima the fixed base is a singleton or an adjacent pair, both of which have no exact ordinary representation. Its moment satisfies $\log_2 N_0=O(\sqrt{H_0})<H_0$ for sufficiently large $H_0$. The number of ordinary marks at or above $H_0$ is bounded by an absolute constant, uniformly over this whole range of $a$, since $\log_2 W_3(T)\le4H_0+O(\sqrt{H_0})$. Hence the nonzero low discrepancy and the finite valuation-profile argument allow at most an absolute constant number of $h$ per minimum on the shell. Summing $O(\sqrt{H_0})$ over dyadic $H_0\le X$ gives the assertion. This is a count of possible exceptions outside any finite checked interval. [Proof of the valuation-profile bound](SparseRemoteSupports.md)
