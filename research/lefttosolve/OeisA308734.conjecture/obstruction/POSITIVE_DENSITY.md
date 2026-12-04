# Many representations on a positive proportion of each residue class

Let $H(n)$ be the number of distinct exponent quadruples $(a,b,c,d)\in\mathbb Z_{\ge0}^4$ such that
$$
 n=4^a9^b+4^c25^d+x^2+y^2
$$
for some $x,y\in\mathbb Z_{\ge0}$. A quadruple counts once, regardless of the number of choices of $x,y$.

**Density theorem.** For each $r\bmod8$ there exist constants $\delta_r,\gamma_r>0$ such that for all sufficiently large $X$,
$$
 \#\{n\le X:n\equiv r\pmod8,\ H(n)\ge\gamma_r(\log X)^{D_r-1/2}\}
 \ \ge\ \delta_r X .
$$
The values of $D_r$ are given below. They give the correct order of the mean multiplicity in each class. This is an application of Radomskii's 2026 preprint to Sun's particular count. The estimate allows a positive proportion of exceptional integers in each class, and supplies no pointwise bound on $H(n)$.

| $r$ | Residual class $t\bmod8$ | $U=4^a9^b\bmod8$ | $V=4^c25^d\bmod8$ | $D_r$ | Multiplicity exponent |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 4 | $7/2$ |
| 1 | 1 | 0 | 0 | 4 | $7/2$ |
| 2 | 2 | 0 | 0 | 4 | $7/2$ |
| 3 | 2 | 0 | 1 | 3 | $5/2$ |
| 4 | 4 | 0 | 0 | 4 | $7/2$ |
| 5 | 5 | 0 | 0 | 4 | $7/2$ |
| 6 | 5 | 0 | 1 | 3 | $5/2$ |
| 7 | 5 | 1 | 1 | 2 | $3/2$ |

A zero in either restricted-square column means the exponent of 2 is at least 2. A one means the exponent of 2 is zero. In these families the other exponent is positive.

## Analytic input

For a set $A$ of positive integers define $A(Y)=\#(A\cap[1,Y])$ and use the stronger pair-count convention $A(Y,h)=\#\{z\in A:z\le Y,\ z+h\in A\}$ for integers $h\ge1$. We use Theorem 1.1 of Radomskii. With $\eta(Y)=\sqrt{\log Y}$ its assumptions are
$$
 A(Y)\asymp Y/\eta(Y),\quad A(Y/2)\gg A(Y),\quad
 A(Y,h)\ll (h/\varphi(h))Y/\eta(Y)^2
$$
uniformly for integers $h\ge1$. Applied to $j$ multiplicatively independent fixed bases $g_1,\dots,g_j$, the theorem gives at least $\kappa Y$ integers $m\le Y$ for which
$$
 m=z+g_1^{e_1}\cdots g_j^{e_j},\qquad z\in A,\quad e_i\ge1,
$$
has at least $\lambda(\log Y)^{j-1/2}$ distinct exponent tuples. Here $\kappa,\lambda>0$ are constants, and $j\ge1$ makes the factor $(\log Y)^j/((\log Y)^j+\eta(Y))$ bounded below. The proof of Radomskii's Theorem 1.2 establishes the required counting asymptotic and pair upper bound for the set $T$ of positive integers with every prime factor 1 modulo 4, including 1. The one-endpoint correlation estimate for $T$ is also given in Example 2 of the earlier paper. Each $z\in T$ is a sum of two integer squares. [A. Radomskii, *Variants of Romanoff’s theorem*, Example 2](https://arxiv.org/abs/2504.09954v7). [A. Radomskii, *A Romanoff-type theorem for a multiset of products of powers*, Theorems 1.1–1.2 and proof of Theorem 1.2](https://arxiv.org/abs/2609.38207)

Here is a residual set $A_t$ satisfying these hypotheses in each needed class. Let $T_1,T_5$ be the subsets of $T$ congruent to 1 and 5 modulo 8. Every member of $T$ is in one of the two classes. For $i=1,5$, map $u\in T$ with $u\le Y/5$ to $u$ if $u\equiv i\bmod8$ and to $5u$ otherwise. Multiplication by 5 interchanges the classes and preserves $T$; the image is in $T_i(Y)$ and fibers have size at most two. Hence $T_i(Y)\asymp Y/\sqrt{\log Y}$, and the pair estimate follows by inclusion in $T$. Set $A_1=T_1$, $A_5=T_5$, $A_2=2T$, $A_4=4T$, and $A_0=8T$. Each scaled set consists of sums of two squares in its indicated residue class. Its elements have that class since $T\subset1\bmod4$. For $k=2,4,8$, the counting function of $kT$ is $T(Y/k)$ and its pair count is zero unless $k\mid h$, in which case it is $T(Y/k,h/k)$. The inequality
$$
 (h/k)/\varphi(h/k)\le h/\varphi(h)
$$
follows from the prime-product formula and verifies the uniform pair bound. All five sets satisfy the required doubling lower bound by their two-sided estimates.

## One variable product followed by translations

Fix a row of the table and put $Y=X/2$. If $U\equiv0$ in the row, take $j=2$ and apply the theorem to $A_t$ with bases $4,9$. For each $m$ supplied by the theorem, discard representations with $a=1$; there are at most $1+\log_9 Y$ of them, since $b$ determines the residual. For sufficiently large $Y$ this costs less than half of the lower bound proportional to $(\log Y)^{3/2}$. All remaining first offsets have $a\ge2$. If $U\equiv1$, take $j=1$ and use base 9, setting $a=0$. Thus there is a set $G\subset[1,Y]$ of at least $\kappa'Y$ integers, all congruent to $t+U\bmod8$, and each of its members has at least $\lambda'(\log Y)^{j-1/2}$ valid first exponent pairs.

If $V\equiv0$, take $W=\{4^c25^d\le Y:c\ge2,\ d\ge1\}$ and put $\ell=2$. If $V\equiv1$, take $W=\{25^d\le Y:d\ge1\}$ and put $\ell=1$. In the first case unique prime factorization distinguishes all exponent choices. The bound $|W|\asymp(\log Y)^\ell$ follows by restricting each varying exponent to make its power at most $\sqrt Y$ for the lower estimate and by bounding each power by $Y$ for the upper estimate.

For $1\le n\le X$, write $J(n)=\#\{w\in W:n-w\in G\}$. Every pair in $G\times W$ contributes, so
$$
 \sum_{n\le X}J(n)=|G||W|\ge(\kappa'/2)X|W|,\qquad
 0\le J(n)\le |W|.
$$
At least $(\kappa'/4)X$ integers consequently have $J(n)\ge(\kappa'/4)|W|$. They are all in the required residue class. Different $w$ give distinct second exponent pairs, and each associated $m=n-w$ provides the displayed number of first pairs. The resulting lower bound on $H(n)$ has exponent $j+\ell-1/2=D_r-1/2$.

## Upper bound on the mean

For $r=0,1,2,4,5$ there are $O((\log X)^4)$ candidate exponent tuples with $U+V\le X$. If $r=3$ or $6$, at least one of $a,c$ is at most 1, since otherwise $U+V\equiv0\bmod8$ and a sum of two squares would be $3$ or $6\bmod8$. There are $O((\log X)^3)$ candidates. For $r=7$, exactly three of the four squares must be odd and the fourth is $4\bmod8$, forcing $(a,c)\in\{(0,0),(1,0),(0,1)\}$. This gives $O((\log X)^2)$ candidates.

For any fixed tuple there are $O(X/\sqrt{\log X})$ possible residuals in $[0,X]$ by the Landau–Ramanujan theorem, including zero. Summing over tuples gives
$$
 \sum_{\substack{n\le X\\ n\equiv r\ (8)}} H(n)
       \ll X(\log X)^{D_r-1/2}.
$$
The density theorem gives the matching lower bound for this sum. The missing requirement for Sun's conjecture is $H(n)>0$ for every $n>1$, including each possible exception to these density estimates.
