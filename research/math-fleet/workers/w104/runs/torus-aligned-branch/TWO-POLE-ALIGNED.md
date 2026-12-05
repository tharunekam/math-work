# The two-pole aligned trace map for $u>D$

Let $D$ be fixed odd, neither Gold nor Kasami, and put $D-1=2\ell r$, where $\ell$ is a power of two and $r$ is odd. Then $r\ge3$. For an odd $u>D$, put $k=(u-D)/2$ and $M=(D-1)/2$. Let $c$ be the constant-field degree of the splitting field of $X^D+(X+1)^D-Y$. An exponent on $\mathbb F_{q^2}$ has ground residue $D$ modulo $q-1$ and torus residue $u$ or $-u$ modulo $q+1$.

For $k\ge2$ define an exceptional set of indices by
$$
 {\cal E}_r=
 \{k\text{ odd}:k\mid r\}\ \cup\
 \{k\text{ even}: k-\operatorname{oddpart}(k)=r\}.
$$
All its members are at most $2r$. **If $k\notin{\cal E}_r$ and $\operatorname{oddpart}(c)\mid m$, both signs yield at least six inputs at one derivative output for $q=2^m\ge16u^2D^4$. If also $\gcd(k,r)=1$, this holds for every such $q$, independently of $c$.** In particular the first conclusion holds for every $u>D+4r$ on the indicated congruence class of $m$. For each eligible $D\le255$ it holds in all degrees once $q$ reaches the bound, by the [published bounds on $c$](../negative-powers/INTEGER-FULL-FIBRES.md).

The special cases left by this sufficient criterion have explicit indices. They should not be interpreted as actual four-uniform permutations. The coprime subcase $\gcd(k,M)=1$ has a further unconditional conclusion covering *all* $k\ge2$, proved below.

## The two poles

Keep the geometric ground splitting field $N/l(Y)$ and the [ground-pair component](ALIGNED-TORUS-OBSTRUCTION.md), where $l$ is algebraically closed in characteristic two. The trace field is $E=l(T)$, $L=l(W)$ with $T=W^2+W+\eta$, and
$$
       G(T)=Y=\frac{P_u(T)}{T^k}.
$$
This has degree $M+k=(u-1)/2$ and precisely two poles. They have orders $k$ at zero and $M$ at infinity. The numerator has constant and linear coefficients one. The original trace-side derivative at the two inputs outside the ground field is $G(T)^2$, by the norm calculation in the aligned branch theorem; rational $W$ has $T\ne0$ when $\operatorname{Tr}(\eta)=1$.

Let $I=E\cap N=l(V)$ and $G=J\circ V$. If $J$ has two poles, each must have just one preimage under $V$, and the two preimages must be zero and infinity. After a Möbius change of $V$, it is a scalar times $T^f$ or $T^{-f}$, where $f=\deg V$. Since the Laurent expansion of $G$ has two consecutive nonzero terms at zero, this forces $f=1$. Otherwise $J$ has one pole and can be taken polynomial. Then $V$ is Laurent with poles at zero and infinity, and $j=\deg J$ divides $k$ and $M$.

We next exclude $E\subset N$ when $k\notin{\cal E}_r$. The tame inertia factor of the ground normal extension above infinity has order $r$. A pole of odd order $k$ inside this extension requires $k\mid r$. At a pole of even order $k$, the derivative of the local parameter $1/G=T^k/P_u(T)=T^k(1+T+\cdots)$ has order exactly $k$. The different exponent is consequently $k$ and the Swan conductor of the degree-$k$ local permutation action is one. All positive ground upper groups are the same elementary abelian wild group up through jump $1/r$, and trivial thereafter, by the ground local normal form. On the $k$ local sheets its orbits have power-of-two size; because inertia is transitive and the tame quotient has odd order, their number is $\operatorname{oddpart}(k)$. The Swan conductor equals $(k-\operatorname{oddpart}(k))/r$. Thus an even pole occurring in the ground splitting field requires $k\in{\cal E}_r$ as well.

A polynomial $J$ of even degree $j$ is also impossible when $k\notin{\cal E}_r$. Here $k$ is even. At zero $V$ has pole order $a=k/j$. At the pole of $J$, wild ramification gives different exponent at least $j$. The tower formula at zero then yields
$$
      k=\delta_G=\delta_V+a\delta_J\ \ge\ (a-1)+aj=k+a-1 .
$$
Therefore $a=1$, $j=k$, and the pole of $J$ is locally isomorphic to the degree-$k$ extension just excluded. We conclude that $I$ is a polynomial quotient of odd degree $j\mid\gcd(k,r)$. This includes $j=1$. Normalize $V$ by its leading coefficient at infinity and its Laurent constant term. The intermediate field is stable under binary Frobenius, so the normalized $V$ and its outer polynomial $J$ are binary.

## No additional quadratic extension above the common field

Since $N$ is Galois, $[L\cap N:I]\le2$. Suppose the common intersection doubles. Its quadratic cover over $l(V)$ must become $W^2+W=T+\eta$ over $E$. We show it cannot branch at a finite value of $V$. The Laurent polynomial $V$ has pole order $a=k/j>1$ at zero. Indeed, $a=1$ would mean $k=j$ is an odd divisor of $r$, one of the excluded exceptional cases.

Every finite fibre $V=\beta$ has a point of odd ramification index. Otherwise all its zeros have even multiplicity. If $a$ is even, its numerator over $T^a$ is a square, forcing $V$ to be inseparable. If $a$ is odd the same numerator condition writes $V-\beta=T U(T)^2$ for some rational $U$, hence $V+TV'=\beta$. Differentiating $G=J(V)$ gives
$$
 G+TG'=J(V)+(V+\beta)J'(V).
$$
The right side is a polynomial in $V$ and so has pole order a multiple of $a$ at zero. But $k$ is odd here. In $G=T^{-k}(1+T+\cdots)$ the leading odd power cancels in $G+TG'$ and the next one survives. Its pole order $k-1$ is coprime to $a\mid k$, a contradiction.

Thus any finite quadratic branch over $l(V)$ would retain ramification after pullback to an odd-index, hence tame, point in $E$. This contradicts the physical Artin–Schreier extension, which is unramified at all finite $T$ (and the preimages in question are finite and nonzero). The quadratic can only branch at the pole of $V$. The local ground break bound after the tame $j$ base change is $j/r$, excluding such quadratic ramification if $j<r$.

If $j=r$, a quadratic with only that branch and upper jump at most one has equation $Z^2+Z=\lambda V+\mu$, $\lambda\ne0$. This follows by reducing all even pole exponents in an Artin–Schreier presentation. Its pullback to $E$ must equal the physical class $T+\eta$. Since $r\mid k$, $a=k/r>1$ and $a\ne2$ (as $k=2r$ is exceptional). Locally at zero, tame $J$ and the shape of $G$ force
$$
 V=C T^{-a}(1+T+\cdots),\qquad C\ne0:
$$
the $V^j$ contribution is the only one reaching pole orders $k,k-1$ since $a>1$. If $a$ is odd then $\lambda V+T$ has an odd leading pole. If $a$ is even and $a>2$, removing the leading even pole leaves an odd pole $a-1>a/2$. Either way this Artin–Schreier class is ramified at zero, impossible. Hence $L\cap N=I$ has odd degree.

## The physical component and the coprime family

The binary-center and Sylow arguments in [Odd quotient descent](ODD-QUOTIENT-DESCENT.md) now give a geometrically integral joint component over every $\mathbb F_q$ with $\operatorname{oddpart}(c)\mid m$. If $\gcd(k,r)=1$, the entire trace field is linearly disjoint from the ground normal field, so there is a joint component over every $\mathbb F_q$.

For a ground-pair component of plane degree $h\le D-1$, the two maps have degrees at most $(D-1)^2$ and $u-1$. Castelnuovo–Severi gives genus less than $3u D^2/2$ on the selected joint component. The excluded ground diagonals and line at infinity eliminate at most $3(D-1)(u-1)$ places. The poles of the trace map lie over the already excluded infinite ground output. Hasse–Weil supplies a rational point outside these places when $\sqrt q\ge4uD^2$.

Finally suppose $\gcd(k,M)=1$. Its only local exception for $k\ge2$ is $k=r+1$ a power of two and $M=r$ odd, since $\operatorname{oddpart}(k)\mid r$ in the even exceptional equation. This gives consecutive Mersenne powers $D=2^{v+1}-1$, $u=2^{v+2}-1$. In this case the ground splitting field has constant degree one, independently established in the [Mersenne splitting theorem](../negative-powers/INTEGER-FULL-FIBRES.md). Choose three generic ground inputs representing distinct translation-by-one pairs in its splitting field. Their joint orbit is binary-stable. Its genus is below $3D^3/2$ by applying the same Castelnuovo–Severi estimate to the field of the first two coordinates and the rational field of the third. At most $D(D-1)^3$ geometric places lie above the finite branch values and infinity, since the cover has degree at most $(D-1)^3$ and there are at most $D$ such values. Already $\sqrt q\ge4D^3$ gives a rational place outside that set, hence six ground inputs. The displayed $u$-dependent bound suffices. This proves the coprime-$M$ conclusion without a local exception.

## Exact polynomial audit

The executable checks binary odd-outer candidates independently from their principal parts at both poles. For each odd $j\mid\gcd(k,r)$ it forms the normalized $j$-th approximate root at infinity and zero, matching the constant terms and testing the complete cleared-denominator identity. A binary common quotient can always be normalized so both Laurent leading coefficients are one and the penultimate coefficient of its monic outer polynomial is zero. This normalization is appropriate for the necessary binary tests. Each recorded identity is an actual decomposition and by itself makes no assertion about a common ground subfield.

For all 31,875 input pairs $7\le D\le255$, $2\le k\le256$ (including exceptional ground families as algebraic test inputs), there are 7,174 candidate odd indices, 4,644 with matching constants and four exact binary Laurent compositions. All four occur in the explicit exceptional index set. The computed polynomials and reproducible checks are included.
