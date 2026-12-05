# A cubic uniform exclusion for every positive proper odd rational exponent

Let $1<a<b$ be coprime odd integers, $n=2m$, $q=2^m$ and $N=q^2-1$. Suppose $\gcd(ab,N)=1$. If

$$q\ge7[a(b-1)]^3,$$

the exponent $a/b$ modulo $N$ has differential uniformity at least six over $\mathbb F_{q^2}$. Its inverse and all Frobenius rotations have the same property. The bound is uniform in $a,b$: it applies separately to every rational representation of an exponent at a given degree. The case with smaller odd index one includes the Gold and Kasami powers and is outside the theorem.

This is an ordinary mathematical proof. It gives a necessary restriction on exponents relevant to OEIS A401119. The full registered classification in all even dimensions remains open. Let $k=\overline{\mathbb F}_2$.

## A canonical common right factor

Put $z=X^2+X$, $M_j(X)=X^j+(X+1)^j$. For odd $j>1$, this is a monic polynomial in $z$ of degree $(j-1)/2$; it is invariant under $X\mapsto X+1$ and monic of degree $j-1$ in $X$. The change $w=(X+1)/X$ identifies its simple roots in $X$ with nontrivial $j$th roots of unity. On the $z$-line these roots collapse in reciprocal pairs; the additive map from $X$ to $z$ is unramified at all finite points. Write $A=M_a$, $B=M_b$ as polynomials in $z$. They are squarefree and coprime. The separable folded map is

$$ F(z)=A(z)^b/B(z)^a,\qquad K=\deg F=a(b-1)/2. $$

It has finite zeros of order $b$, finite poles of order $a$, and a unique additional zero of order $h=(b-a)/2$ at infinity. Odd pole orders give separability.

Choose a Lüroth generator $W$ for $\mathbb F_2(A,B)\subset\mathbb F_2(z)$. We can take $W$ to be a polynomial over $\mathbb F_2$: the only pole of $A(z)$ is the rational point at infinity, so its image on the intermediate rational curve is a rational point with just one point above it. Send that intermediate point to infinity by a rational coordinate change. Then the map $z\mapsto W$ is polynomial and totally ramified at infinity, and $A,B$ are polynomials in $W$. The identities of function fields are preserved on adjoining $k$, giving $k(W)=k(A,B)$. Put $f=\deg W$ and factor $F=U(W)$, with $U$ over $\mathbb F_2$. Thus $f$ divides both $(a-1)/2$ and $(b-1)/2$, hence divides $h$. In particular $f$ is prime to $ab$.

Every geometric intermediate inner degree $1<f'<b$ for $F$ factors both $A$ and $B$. To see this, let $F=U'(V(z))$ correspond to any such intermediate field over $k$, using Lüroth. If the inner fibre of $V(\infty)$ included a finite zero, the outer index there would divide both $h$ and $b$, hence equal one. The inner index at that finite zero would then be $b>f'$. Thus this fibre consists solely of infinity, $f'\mid h$, and $V$ can be chosen polynomial. In each other inner fibre mapping to zero, all original points have equal total index $b$. Their common inner index divides both $b$ and $f'$, hence equals one. Every finite zero is in a whole unramified inner fibre. Consequently $A(z)$ is, up to a constant, the product of the polynomials $V(z)-c$ over their distinct fibre values. The same argument applies to the poles of $F$, all finite and of index $a$, to show $B\in k[V]$. Therefore $k(A,B)\subset k(V)$.

A nontrivial block for geometric monodromy of $U$ of size $d>1$ corresponds to an inner degree $d$ on its sheet curve. If $fd<b$, the preceding paragraph applied to the resulting inner field of $F$ would give $k(A,B)\subset k(V)\subsetneq k(W)=k(A,B)$, a contradiction. Thus every nontrivial block for $U$ has size at least $b/f$. The entire sheet set also satisfies that lower bound since $K\ge b$.

## The outer zero cluster has at least two sheets

At each finite zero and pole of $F$ the inner map $W$ is unramified because $A$ and $B$ separately factor through $W$ and have simple roots. Thus the outer zero fibre has one distinguished point with index $H=h/f$ and all remaining points have odd index $b$. Suppose $h\ge2$. We prove $H\ge2$. This is immediate for $f=1$. For $f>1$, observe that $A'(0)=1$ as a polynomial in $z$: at $X=0$ both $X^2+X$ and $X^a+(1+X)^a$ have slope one. Hence $W$ is unramified at $z=0$. There is at least one other geometric point in this inner fibre.

The index of $F$ at $z=0$ above value one is $a$. Indeed in $w=(X+1)/X$ one has $z=w/(1+w)^2$ and $F=(1+w^a)^b/(1+w^b)^a$ with expansion $1+w^a+\cdots$ at $w=0$. Thus the outer index of $U$ at $W(0)$ is $a$, and the index of every additional point in the inner fibre is divisible by $a$. Write $b-a=sr$, with $s$ a power of two and $r$ odd. Away from zero, poles, and $w=0,1,\infty$, the logarithmic derivative of $F$ is

$$ \frac{w^{a-1}(1+w^{b-a})}{(1+w^a)(1+w^b)}. $$

Thus any other ramified point above one is represented by a nontrivial $r$th root of unity, forcing $r\ge3$. The derivative has zero of order exactly $s$ there and $w\mapsto z$ is unramified there, so its ramification index is at most $s+1$. This already bounds $a\le s+1$; precise indices are unnecessary. Now $f\le(a-1)/2\le s/2$, and $H=sr/(2f)\ge r\ge3$. This proves the assertion.

## A supported alternating group for the outer quotient

Let $G_0$ denote the geometric monodromy of $U$. At zero, its inertia acts transitively on the $H$ generic sheets tending to the distinguished point; call this set $S$. Over the algebraically closed residue field, the completed extensions associated with each other cluster are tame of degree $b$. Their normal closures lie in the same cyclic tame extension of degree $b$. The kernel $J$ of inertia on those other sheets therefore has index dividing $b$. Its equal-sized orbits on $S$ number a divisor of both $H$ and the index of $J$. Since $\gcd(b,H)=1$, $J$ acts transitively on $S$, fixing its complement pointwise.

Choose an inclusion-minimal global block $C$ containing $S$. The action of its setwise stabilizer on $C$ is primitive. Indeed any system of nontrivial proper subblocks under that stabilizer extends by translation to a block system on all sheets. If one subblock meets both $S$ and its complement, $J$ fixes an exterior point in it and hence preserves it, forcing it to contain all of $S$. This contradicts minimality. Otherwise $S$ is a union of entire subblocks. Their size would be at most $H$, while every nontrivial global block has size at least $b/f>2H$.

The nonsingleton set $S$ is a Jordan set for this primitive action: its pointwise exterior stabilizer is transitive on it. Marggraff's theorem states that in a finite primitive group other than the symmetric or alternating group, every nonsingleton Jordan set occupies at least half the degree. Here $|C|\ge b/f>2|S|$. Consequently the action induced on $C$ is alternating or symmetric, and $|C|\ge5$. The normal closure of $J$ under the block stabilizer is supported in $C$, acts nontrivially, and induces a normal subgroup of this alternating or symmetric group. Hence $G_0$ contains the full alternating group on $C$ acting trivially outside $C$. [P. J. Cameron and I. M. Wanless, *Covering radius for sets of permutations*, p. 16 immediately before Proposition 17](https://maths.qmul.ac.uk/~pjc/preprints/cw.pdf)

On the entire outer sheet set form the hypergraph of supports of **all** pure 3-cycles in $G_0$. Its components are permuted by every arithmetic normalization of $G_0$. A connected collection of such 3-cycles generates the alternating group on its union, as shown in the [supported hypergraph argument](POSITIVE-JORDAN-BLOCKS.md). The component $D$ containing $C$ has size at least five. Geometric transitivity makes all components translates. The triples of ordered distinct tags lying in a single component form one geometric orbit, since the supported alternating group on each component acts triply transitively. The orbit is stable under arithmetic Frobenius.

## Simultaneous lifting to three original sheets

The cover $F=U(W)$ and the map forgetting the original sheet and retaining its $W$-tag are defined over $\mathbb F_2$. The original geometric monodromy surjects onto $G_0$. We show that the entire inverse image of the outer triple orbit is a single geometric orbit. Take a tuple with its three outer tags in $D$. Using the supported alternating group on $D$, place any chosen one of these tags in $S$ and the other two outside $S$. This is possible because $S\subset C\subset D$, $H\ge2$, and $|D|>2H$. Lift this outer permutation to the original geometric group.

For the original cover above zero the same tame-kernel argument gives a subgroup transitive on the $h$ original sheets tending to infinity and fixing every exterior sheet pointwise. These $h$ sheets consist exactly of the $f$-element fibres of the $H$ tags in $S$, using the polynomial inner map. The stabilizer of the chosen tag in this subgroup is transitive on its $f$ lifts: an element carrying one lift to another necessarily preserves their common tag. Both other tags now lie outside $S$, so this subgroup fixes each of their original lifts pointwise. After conjugating back we may change the first chosen lift arbitrarily without changing the other two. Repeating this construction for the other chosen tags proves transitivity on the full product of the three lift fibres. Geometric transitivity already holds between the outer tuples. The inverse image therefore consists of one geometric orbit and, by equivariance, is itself stable over $\mathbb F_2$.

## Actual finite-field derivative fibres

The stable orbit gives a geometrically integral component over $\mathbb F_2$ of the ordered triple of distinct original sheets. Hasse–Weil on its smooth projective model leaves rational triples of finite nonzero $z$ away from branch and endpoint values for every sufficiently large $q$. For each $z$, let $t=1/z$, choose either root of $w^2+tw+1$ over $\mathbb F_{q^2}$ and put $x=(1+w^b)^{-1}$. The two reciprocal choices are $x$ and $x+1$; distinct $z$ give disjoint pairs. The common folded value is the $b$th power of their derivative output for the exponent $a/b$. Invertibility of $b$ makes these outputs equal. For $h=1$, the [separate opposite-residue theorem](POSITIVE-OPPOSITE-PARITY.md) already supplies eventual six-input fibres for all eligible even degrees.

The [positive Fermat cubic transfer](POSITIVE-ISOLATED-CYCLE.md) applied to this all-eligible-degree eventual result gives $q\ge7[a(b-1)]^3$. It uses [W104's Fermat complete-intersection and prime-extension descent](https://github.com/tharunekam/math-work/blob/096daea9c177b3605d5c739b05357fe1e10449a1/research/math-fleet/workers/w104/runs/h4-output-degrees/split-specializations/NEGATIVE-RATIONAL-CUBIC.md). The bound is for six distinct inputs. It does not require splitting the full original generic fibre.

## Independent checks and scope

Two independent reviews checked the common-field descent, the strict half-degree hypothesis in Marggraff's theorem, the supported alternating subgroup and the simultaneous lifts. The proof above is an ordinary mathematical result. The local finite counterexample searches are separate and reproducible.

* `positive-common-factor-check.py` examined all 423,007 coprime odd pairs with $1<a<b\\le2047$ and $h\\ge2$. In 5,206 cases degree divisibility alone allowed a putative $H=1$. Univariate gcds after finite-field specializations excluded every one, using extension-field values for 1,076 cases. It also checked the known exact common degree in 31 pairs of Gold indices.
* `positive-group-counterexamples.py` enumerated all 29 conjugacy classes of transitive groups in degrees two through six, including 14 primitive groups and 186 nonsingleton Jordan sets. All 25 strict half-degree cases had the required alternating/symmetric action and triple orbit. It then tested 24 imprimitive actions on double or triple lifts built from all invariant codes of the indicated alternating/symmetric tag groups. All 12 satisfying the local hypothesis had the full triple lift orbit; each of the other 12 displayed deficient lifts.
