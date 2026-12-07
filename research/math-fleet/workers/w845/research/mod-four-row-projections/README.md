# Which rows suffice to complete every sign prescription modulo four?

In the normalized signed Euler product $C=\prod_{w=1}^9F_w$, each $F_w$ has constant coefficient 1 and an independently chosen sign at every positive multiple of $w$. Fix a set $S$ of **free** row weights and prescribe all coefficients in the remaining rows. Call $S$ universal if **every** such prescription extends to an infinite signing whose product coefficients lie in $\{0,1,-1\}$ modulo four.

**Classification.** The universal sets are exactly those that contain 1, or contain 2 and at least two of 3, 5 and 7. In particular six complete rows, including the first, may be prescribed arbitrarily. There are 320 universal subsets and 192 others. The conclusion concerns congruences modulo four; integer flatness has additional constraints.

| Minimal free sets avoiding 1 | Independent equations per period | Free target bits per completed period | Maximum block length in supplied construction |
|---|---:|---:|---:|
| 2, 3, 5 | 2,688 | 2,172 | 116 |
| 2, 3, 7 | 2,880 | 1,980 | 126 |
| 2, 5, 7 | 3,456 | 1,404 | 172 |

Here free target bits count choices of the output signs, with the earlier complete blocks held fixed. The maximum block lengths imply deterministic rules with lookahead at most 115, 125 and 171 weighted degrees, respectively.

## Linear system with fixed rows

Let $A=\prod_w(1-x^w)^{-1}$ be the unsigned integer series. Work over the binary field in the remaining calculation. Put $D=\prod_w(1+x^w)$, $p=A\bmod2=1/D$, and $R_n=\lfloor A_n/2\rfloor\bmod2$. Encode raw minus signs by a series $B_w$ supported on positive multiples of $w$. Encode minus signs of a flat target by $b_n$, allowed only when $n>0$ and $p_n=1$. The proposed target is $p_n-2b_n$ using the representatives 0 and 1 for $p_n$.

Expanding the signed product modulo four gives the exact criterion
$$D(R+b)=\sum_{w=1}^9 (1+x^w)B_w.$$
For each free $w$, multiplication by $1+x^w$ bijects binary series on positive multiples of $w$. The free right-hand summands therefore generate exactly the series supported on positive indices divisible by some free weight. One can allocate each such index to its smallest free divisor and invert each triangular factor. With row 1 free every target can be attained, as in the earlier triangular construction.

Write $J_S=\{n\ge1:w\nmid n\text{ for every }w\in S\}$. The only equations for the unknown target are
$$[x^n]Db=[x^n]\left(DR+\sum_{w\notin S}(1+x^w)B_w\right),\qquad n\in J_S.$$
On a horizon $H$, the matrix has rows in $J_S\cap[1,H]$ and columns at the odd parity sites in $[1,H]$. Its $(n,k)$ entry is $[x^{n-k}]D$, with negative indices giving zero. If row 1 is prescribed, its summand $(1+x)B_1$ can realize any right-hand side, so full row rank is both necessary and sufficient for universal completion through $H$.

## Constructing infinite completions

Put $T=10080$. The primary checker divides $1+x^T$ by $D$ over the binary field and obtains zero remainder. The quotient has degree $T-45$, so the parity mask $1/D$ is periodic from its constant term. Every possible row weight divides $T$ and $J_S$ repeats as well. The matrix using rows and columns in any translated period is identical to the initial block. Earlier unknowns are already fixed and contribute a known right-hand side.

The verified ranks for the three minimal free sets appear in the table. Each equals the complete row count. There are 4,860 odd sites per period, giving exactly the indicated number of independent target bits. Choose any solution in the first block and continue successively. The supplied shorter block partitions work by the same argument. Every fixed raw coefficient entering a block equation is at or below its end. Choosing a deterministic solution in each block and then allocating and inverting the free-row summands yields the stated lookahead bounds.

## Sharp finite failures

| Inclusion-maximal nonuniversal free sets | First failure | Prescription on all other rows |
|---|---:|---|
| 2, 3, 4, 6, 8, 9 | 10069 | All plus except the first-row sign at 10069 |
| 2, 4, 5, 6, 8, 9 | 43 | All plus |
| 2, 4, 6, 7, 8, 9 | 57 | All plus |
| 3, 4, 5, 6, 7, 8, 9 | 2 | All plus |

For each row of the table the certificate gives an explicit sum of equations with zero left-hand side and right-hand side one. Its final index is the first rank defect, so all prescriptions through the preceding degree are feasible. In the first case the observed indices are exactly $1,13,\ldots,10069$. Rows 2 and 3 cover the same indices as that maximal set; thus just these two rows suffice for every prescription through 10068. Additional free weights preserve universality, and a prescription impossible with a given set of free weights remains impossible after fixing more rows. The checker verifies the three minimal positive sets, row 1, and four maximal negative sets classify all 512 masks.

## Independent verification

Run **python3 -I replay.py** from the packet directory. The primary program works with rows of the cleared matrix $D$ and records explicit lower-bound witnesses. The second uses the inverse kernel $p=1/D$ on the complementary sites. Its unknowns are impulses at multiples of a free row, and its equations require the correct second bit at every even-parity output. It finds 5,220 independent even-output equations per period for each minimal free set and reproduces all four first failures. It independently checks the explicit contradictory prescriptions using exact integer partition counts. It also verifies every shorter block using this second matrix.
