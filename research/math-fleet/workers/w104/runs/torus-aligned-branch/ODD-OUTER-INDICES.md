# All common outer factors have odd degree in the interior

Use the ground splitting field and trace input of [Ground infinity](GROUND-INFINITY.md). Write $D-1=2\ell r$ with $\ell$ a power of two and $r$ odd. Put $M=\ell r$, $k=(D-u)/2$, $P=(u-1)/2=M-k$ and $G(T)=T^k P_u(T)$ over algebraically closed constants of characteristic two.

**If $k\ge2$, then every nontrivial polynomial outer factor of $G$ that gives a subfield of the ground splitting field has odd degree.** The quadratic trace lift is already handled in the preceding note.

## The two local restrictions

Suppose $G=J\circ V$ gives such an intermediate field. Write $j=\deg J$ and $f=\deg V=M/j$. The ground splitting field is unramified over zero. Since $G$ has a zero of multiplicity $k$ at the origin, $f\ge k$.

If $j$ is even, its degree-$j$ polynomial cover is wild at infinity. The ground polynomial $X^D+(X+1)^D$ is $(Z^{2\ell}+Z+c)^r$ in a formal coordinate there. After adjoining the tame $r$-th root of the output variable, the remaining local normal extension is elementary abelian. Every nontrivial quadratic character has an Artin–Schreier equation with right side a nonzero constant times the tame parameter of pole order one. The [ground local normal form](../negative-powers/INTEGER-FULL-FIBRES.md) establishes this description. Thus the maximum upper break over the original base is $1/r$. The degree-$j$ permutation representation has positive integral Swan conductor bounded above by $(j-1)/r$. It follows that $j>r$, hence
$$
                 2\le k\le f<\ell.
$$
In particular $M$ is even. Since $j$ is even, differentiating the composition gives $\deg G'\le M-f-1$.

## The first odd exponent below the leading term

In characteristic two the coefficient formula for the reversed Dickson polynomial gives
$$
 [T^{P-i}]P_{2P+1}(T)=\binom{P+i}{2i}\pmod2.
$$
This also follows by induction from $P_{n+2}=P_{n+1}+TP_n$, $P_0=0,P_1=1$. Lucas's theorem says this coefficient is odd exactly when $P-i$ and $2i$ share no set binary digit.

Put $t=v_2(P(P+1))\ge1$. The least odd $i$ with nonzero coefficient is $2^t-1$. For smaller odd $i$, choose its least zero bit $b$ among positions $1,\ldots,t-1$. Bit $b$ of $2i$ is one. Modulo $2^t$, $P-i$ is either $-i$ or $-1-i$. Both have bit $b$ equal to one. At $i=2^t-1$, $P-i$ is zero or one modulo $2^{t+1}$, so every bit selected by $2i$ is zero. This index is at most $P$.

Since $M$ is even, the first odd exponent of $G$ below its leading term is $M-(2^t-1)$. Therefore $\deg G'=M-2^t$. When $2\le k<\ell$, one of $k,k-1$ is even and has valuation strictly below $v_2(\ell)$. As $P=M-k$ and $\ell\mid M$, its valuation is $t$. In particular $2^t\le k$. This gives $\deg G'\ge M-k\ge M-f$, contradicting the chain-rule bound. Every even outer index is excluded.

## An arithmetic range and a finite procedure for every interior pair

For fixed non-Gold, non-Kasami $D$ let $p$ be the smallest odd prime dividing $r>1$. If $k\ge2$ and $pk>M$, no common outer index remains. Indeed any odd one is a divisor of $r$, at least $p$, while $f\ge k$. The field-intersection and genus estimate then give a six-input aligned derivative fibre for both torus signs over every $q=2^m\ge16D^6$. For $p>3$ the guaranteed range extends the earlier wedge. Together with the companion nonaligned theorem, this excludes every normalized rotation for each such fixed pair at sufficiently large degrees.

For unrestricted interior $D,u$, only odd divisors $j>1$ of $r$ with $jk\le M$ require testing. The polynomial part of $G^{1/j}$ at infinity is the unique normalized inner candidate. It has binary coefficients and exact polynomial division tests whether an algebraic-closure decomposition of this outer degree exists. The former untested wild outer case disappears for every interior pair. If an odd composition exists, its zero fibre and other branch values still have to satisfy the ground restrictions.

The verifier tests all 32,131 odd pairs with $D\le511$ and $3\le u\le D-4$, including exceptional ground exponents as polynomial tests. It checked the derivative formula 16,002 times and the incompatible wild inequalities for 12,643 possible even indices. All 7,081 odd candidates failed exact composition before any branch test. The absence of arbitrary odd-degree compositions beyond this census remains open.
