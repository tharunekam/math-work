# The derivative-one spectrum of a cubic norm exponent

Fix positive integers $n,k$, let $K=\mathbf F_{2^n}$, and set
$d=1+2^k+2^{2k}$, $g=\gcd(n,k)$, $Q=2^g$, and $m=n/g$.
The number of $x\in K$ satisfying $(x+1)^d+x^d=1$ is
$$
2[\,2\mid n,\ 2\nmid k\,]+
\begin{cases}
2 & 3\nmid m,\\
Q^2+(-1)^gQ & 3\mid m.
\end{cases}
$$
In particular, if $n$ is even and $x\mapsto x^d$ is a permutation, that fiber has exactly four points. The subfamily $k=1,3,5,\ldots$ gives exponents $7,73,1057,\ldots$ for which an obstruction at output one never occurs in any even permutation degree. Every odd $k$ does have even permutation degrees, since $d\equiv1\bmod3$ and degree two qualifies.

## The two possible sources of roots

Write $\sigma(x)=x^{2^k}$, and write $a,b,c,e$ for $x,\sigma(x),\sigma^2(x),\sigma^3(x)$. Since $x^d=abc$, the root equation is
$$
ab+bc+ca+a+b+c=0.
$$
Subtract its Frobenius image to obtain $(a-e)(b+c+1)=0$. Any root either belongs to $\operatorname{Fix}(\sigma^3)$, or satisfies $b+c+1=0$. In the second case injectivity of $\sigma$ gives $a+b+1=0$, hence $c=a$ and the equation reduces to $a^2+a+1=0$. These two primitive cube roots occur exactly when $n$ is even and $k$ is odd. In that case $\sigma$ interchanges them, $\sigma^3$ interchanges them as well, and both satisfy the initial equation. Thus these two roots are additional to the count in the fixed field.

The permutation consequence also has a short proof without counting the cubic case. For any root with $e=a$, the products $abc$ and $bce$ agree, so $x^d=(\sigma x)^d$. Injectivity gives $a=b=c$ and then $a^2+a=0$. The remaining possibility consists of the primitive cube roots just described. In even degree, a power permutation restricts to a power permutation on the field of order four. Hence it is the identity or Frobenius there and all four elements solve the equation. This argument only uses that $\sigma$ is a field endomorphism and the map $x\mapsto x\sigma(x)\sigma^2(x)$ is injective.

## Count in the fixed field

The automorphism $\sigma$ has order $m$, and its fixed field is $F=\mathbf F_Q$. If $3\nmid m$, its cube has the same fixed field. In that field the expanded equation is $x^2+x=0$, giving two points. If $3\mid m$, then $\operatorname{Fix}(\sigma^3)=L=\mathbf F_{Q^3}$. The three conjugates in the expansion are the conjugates of $L/F$, regardless of the choice of generator of that cyclic group. The equation becomes $e_2(x)=\operatorname{Tr}_{L/F}(x)$, where $e_2(x)$ is the sum of the three pairwise products of the conjugates.

Write $x=t+v$ uniquely with $t\in F$ and $v\in V=\ker\operatorname{Tr}_{L/F}$. This works because the relative trace on $F$ is the identity in characteristic two. Expanding gives $e_2(t+v)=t^2+e_2(v)$, so the remaining equation is $t^2+t=e_2(v)$. With $\chi(u)=(-1)^{\operatorname{Tr}_{F/\mathbf F_2}u}$, the number of $t$ is $1+\chi(e_2(v))$. It remains to sum this character over the $Q^2$ vectors in $V$.

On every line $Fv$, $e_2(\lambda v)=\lambda^2 e_2(v)$. If the line is isotropic, each of its $Q-1$ nonzero vectors contributes $1$. On any other line, summing over the nonzero vectors gives $-1$, because squaring permutes $F$ and a nontrivial additive character sums to zero. Let $I$ count the isotropic lines. Including the origin, the character sum is $1+(Q-1)I-(Q+1-I)=Q(I-1)$.

To count these lines, a nonzero vector of $V$ is isotropic exactly when it is an element of $L^\times\setminus F^\times$ with cube in $F^\times$. Indeed, its characteristic polynomial is then $T^3-N(v)$, either by its two vanished coefficients or conversely because an element outside $F$ has degree three and $T^3-v^3$ annihilates it. In the cyclic quotient $L^\times/F^\times$ of order $Q^2+Q+1$, the number of cosets killed by three is $\gcd(3,Q^2+Q+1)$. Removing the identity coset yields $I=2$ for even $g$, and $I=0$ for odd $g$. The fixed-field count is therefore $Q^2+Q$ or $Q^2-Q$, as asserted.

The result determines one specified derivative fiber for every $n,k$. Other derivative outputs enter the definition of differential uniformity.

## Related results

Kaleyski, Nesheim and Stănică treat the wider exponent family obtained by summing a geometric progression of Frobenius powers. The Frobenius subtraction in their Theorem 3.2 is related to the two cases above. Their stated sufficient conditions concern 0-APN behavior. Kim, Mesnager and Kim study the derivative equation for every output in degree four times the Frobenius index. The calculation above specializes to a single output and allows arbitrary positive degrees. [Kaleyski, Nesheim and Stănică](https://doi.org/10.1007/s12095-023-00651-5) · [Kim, Mesnager and Kim](https://arxiv.org/abs/2305.12645)

## Every output fixed by Frobenius

The same argument evaluates the entire part of the difference table with output $B\in F=\mathbf F_Q$. Write $\chi(B)=(-1)^{\operatorname{Tr}_{F/\mathbf F_2}(B)}$. For every such $B$ its number of inputs equals

$$
2[\,2\mid m,\ \chi(B)=-1\,]+
\begin{cases}
1+(-1)^g\chi(B),&3\nmid m,\\
Q^2+Q\chi(B),&3\mid m.
\end{cases}
$$

The Frobenius subtraction is unchanged because $\sigma(B)=B$. On the fixed field of $\sigma^3$, the equation becomes $x^2+x=B+1$ in degree one, or $t^2+t=e_2(v)+B+1$ in degree three. Thus its character sum gains the multiplier $\chi(B+1)=(-1)^g\chi(B)$. Outside that field the second branch forces $\sigma(x)=x+1$, $\sigma^2(x)=x$, and $x^2+x=B$. There are precisely two such inputs if the quadratic extension of $F$ is contained in $K$ and $B$ has absolute trace one. Indeed, in this case $T^2+T+B$ is irreducible over $F$ and $\sigma$ interchanges its two roots. The two conditions are $2\mid m$ and $\chi(B)=-1$.

If the power map is a permutation in even dimension, $k$ is odd since otherwise $3\mid d$ and $3\mid2^n-1$. Then $g$ is odd and $m$ is even. Also $3\nmid m$: otherwise every element of the cubic subfield of $K/F$ maps to its relative norm in $F$, contradicting injectivity. Consequently the number of inputs equals **four for every trace-one output and zero for every trace-zero output in $F$**. To disprove four-uniformity for such a power permutation, a normalized derivative witness must have output outside $F$.
