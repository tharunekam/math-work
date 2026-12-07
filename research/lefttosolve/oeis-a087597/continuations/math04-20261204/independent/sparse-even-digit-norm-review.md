# Independent review of sparse even-position inputs

I verified [the signed digit identity, norm reduction and large-gap theorem](../fresh-positive/sparse-even-digit-norm.md), SHA-256 `7f4879c4473d144b47858cfe64b8748890f201a5ebc709a6c3e4b52ae2116bdb` (4,197 bytes). The units-absent Sidon construction always fails. In the units-present case and for each fixed $\epsilon>0$, only finitely many successful pairs satisfy $u\le B^{1/3-\epsilon}$. The remaining supports and the original A087597 question are open.

## The exact congruence

Number decimal places from zero at the units digit, and take every odd-position digit to be zero. In $10D(m)$ each positive interior even-index digit $a_i$ contributes $a_i10^i+a_i10^{i+1}$. The units digit contributes only $10a_0$, and the top digit only $a_k10^k$. This gives $10D(m)=11m-a_0-10a_k10^k$. At $k=0$ both corrections apply to the single digit and the result is zero, as required.

For $8m=x^2-1$ and $8D(m)=y^2-1$ this becomes
\[
11x^2-10y^2=80a_k10^k+1+8a_0 .
\]
Conversely this identity with $y$ a positive odd integer implies triangularity of $D(m)$. Modulo 11 one has $-10\equiv1$, $80\equiv3$ and $10^k\equiv1$ since $k$ is even. Thus $y^2\equiv3a_k+1+8a_0\bmod11$.

For $F=\sum_{s\in S}100^s$, the integer $2F^2+F=T_{2F}$ has base-100 coefficients at most five: a distinct unordered pair gives coefficient four, a diagonal gives two, and membership in $S$ adds at most one. No two pairs coincide by the stated Sidon convention. Hence the tens digit of every base-100 block is zero. With $B=100^{\max S}>1$ the highest term is $2B^2$, with no linear contribution there. The units digit is zero if $0\notin S$ and three if $0\in S$. In the first case the required residue is seven, absent from the squares $0,1,3,4,5,9$ modulo 11. In the second case the required residue is nine, an actual square; this congruence does not settle that case. The exceptional singleton $S=\{0\}$ has $B=1$, outside the asymptotic family.

## Divisibility and the three-place estimate

When $0\in S$ and $B>1$, let $u=4(F-B)+1$. Substitution of $x=4B+u$, $a_k=2$, $a_0=3$ and $10^k=B^2$ in the preceding equation gives $(4B+11u)^2-10y^2=110u^2+25$ exactly. For example $S=\{0,1\}$ gives $m=20503$, $D(m)=2553$ and $8D(m)+1=20425$, consistent with the norm identity and the allowed residue.

For an infinite sequence under the stated gap bound, $B$ may be taken to tend to infinity, since each fixed largest exponent allows finitely many supports. Here $u>0$, $u/B\to0$ and $y/B\to4/\sqrt{10}$ for the positive choice of root. Rationalizing the norm identity bounds $|4B+11u-\sqrt{10}\,y|$ by $C u^2/B$. The three real forms in $(y,B,u)$ have nonzero determinant $-\sqrt{10}$, and the three finite-place coordinate forms are independent at both primes. At the real place the product is at most $C u^3$ after multiplying by $B$ and $u$. At the finite places all coordinates are integral and $|B|_2|B|_5=1/B$. Thus the full product is at most $C u^3/B\le C B^{-3\epsilon}$.

Since $F-B\equiv1\bmod100$, $u\equiv5\bmod400$, giving $\gcd(u,B)=5$. The gcd $g$ of $(y,B,u)$ is consequently one or five. Replacing the vector by its primitive multiple $g^{-1}(y,B,u)$ multiplies the total product by $(|g|_\infty|g|_2|g|_5)^{-3}=1$. Its sup norm is comparable to $B$, uniformly on the putative sequence. I checked the typeset statement of Theorem 1.1 in Evertse's exposition: it permits **$r=n=3$**, asks for $r$ forms in general position at each place, and bounds the unnormalized product at primitive points by $C\|\mathbf{x}\|^{r-n-\delta}$. The displayed estimate satisfies that hypothesis for some fixed $\delta>0$ (for example $\delta=3\epsilon$ with a changed constant). This application uses the real algebraic coefficient $\sqrt{10}$ only at the real place. [Theorem 1.1, page 1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf) · [Schlickewei's quantitative theorem](https://www.numdam.org/item/CM_1992__82_3_245_0/)

If one of the finitely many proper rational subspaces contained infinitely many triples, it would give a nonzero rational relation $\alpha y+\beta B+\gamma u=0$ on them. Dividing by $B$ and passing to the limit yields $4\alpha/\sqrt{10}+\beta=0$. Irrationality forces $\alpha=\beta=0$, and then $\gamma=0$ since $u>0$. This eliminates every exceptional subspace. No effective largest exceptional $B$ was proved.

Finally, in one nested infinite Sidon set each positive difference occurs at most once, as a repeated difference yields two distinct unordered pairs with the same sum. Thus consecutive gaps tend to infinity. The sum of earlier base-100 powers is at most $(100/99)$ times the previous largest power, proving $F/B\to1$. This limit alone does not imply a fixed power saving $u\le B^{1/3-\epsilon}$. For instance, the nested supports $\{0,1,3,\ldots,3^j\}$ (with the positive entries precisely powers of three) are Sidon by uniqueness of ternary digits. Their penultimate term is $B^{1/3}$, so $u>4B^{1/3}$. This illustrates a remaining range and does not assert triangular output there. The review concerns ordinary mathematics and includes no Lean run or official verdict.
