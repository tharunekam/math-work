# Two varying singleton positions force two independent constraints

Use the positive integer exponents and fixed low prefix from [SparseRemoteSupports.md](SparseRemoteSupports.md). In a comparable box, if at least two of the high exceptional positions are independent singleton parameters, all possible collision tuples lie in a bounded union of affine spaces of **codimension at least two**. The bound on the number of spaces is uniform in the coefficient magnitudes and the low ordinary prefix, for a fixed number of high marks and a fixed ratio of the box endpoints. This complements the earlier one-equation result. The ordinary support still has completely unrestricted cardinality and span.

## Structure of a profile

At any solution expand $W_1(S)-W_3(T)=0$ by the high variables, keeping the low discrepancy when it is nonzero. Its sign is positive in the boxes considered in the cited proof. Partition into minimal zero blocks and apply the valuation-merger lemma to each block. This determines all relative dyadic exponents in that block from a finite list. In particular every high ordinary singleton exponent is an exceptional subset sum plus a fixed integer, since each block with a positive term also contains a negative exceptional term. Substitute these expressions for the ordinary exponents in all exponent-difference constraints of the blocks. Their simultaneous solutions form an affine space in the exceptional coordinates. Every integer direction of its kernel preserves every block identity. This is an algebraic statement, even at parameter values where translated exponents would cease to be positive or distinct.

If the space had codimension at most one, its rational kernel would contain a nonzero rational vector supported on any two chosen singleton coordinates. Clearing denominators gives an integer direction. We exclude every such direction. A direction on just one coordinate is already ruled out by the linear-coefficient argument of the cited paper. For two nonzero direction coordinates $p,q$, freeze every other coordinate at an actual candidate. The fixed ordinary and exceptional weights are therefore genuine even weights $2^e$ with $e\ge1$. Call their supports $C$ and $B$. Upon introducing a parameter $t$ the two moving exceptional weights are $u t^p$ and $v t^q$, with $u,v$ powers of two. Each ordinary moving weight is a power of two times $t^s$, for $s\in\{p,q,p+q\}\setminus\{0\}$. We included all zero-slope weights in the fixed supports. The putative identity is a Laurent polynomial identity; all moment coefficients are positive.

## Opposite directions and unequal speeds

For $p>0>q$, the exceptional extreme degrees are $p$ and $q$. If $p+q\ge0$ the only possible negative ordinary slope is $q$, so exactly one ordinary mark attains the negative extreme. The corresponding coefficient identity forces $W_2(C)=3W_4(B)$ after cancelling the uniquely fixed power of two. This is impossible modulo four, since both moments are 1 modulo four. If $p+q<0$, the positive extreme gives the same contradiction. This handles also $p+q=0$ without using a relation between the constant terms.

For same-sign slopes reverse $t$ if necessary and write $0<p\le q$. At equal speeds there must be two ordinary marks of slope $p$: the exceptional polynomial has positive linear and quadratic coefficients in $t^p$. Comparing the quadratic coefficients gives $W_3(C)=3W_5(B)$ after cancelling powers of two. The constant terms give $W_1(C)=W_3(B)$, so $W_3(C)\equiv W_5(B)\pmod4$, contradicting the equality and oddness.

For $p<q$, if there is exactly one ordinary mark at the minimum slope $p$, the linear coefficient again forces $W_2(C)=3W_4(B)$. If there are at least two such marks, the coefficient at degree $2p$ is positive. The exceptional support in the parameter has only degrees $0,p,q,p+q$. Hence $q=2p$. The total maximal degree is $3p$, so precisely three ordinary marks, all at slope $p$, remain.

## The $2:1$ case

Let the distinct ordinary coefficients at this slope be $x=2^a<y=2^b<z=2^c$. Comparing the three nonconstant coefficients gives
$$
 \begin{aligned}
 W_2(C)(x+y+z)&=3W_4(B)u,\\
 2W_3(C)(xy+xz+yz)&=3W_4(B)v,\\
 6W_4(C)xyz&=12W_5(B)uv.
 \end{aligned}
$$
All indicated moments are odd. Their valuations in the first two equations force $u=2^a$, $v=2^{1+a+b}$. The last then forces $c=a+2$, so $b=a+1$. Removing powers of two from the first two equations now gives $7W_2(C)=3W_4(B)=7W_3(C)$. Whenever $C$ is nonempty, the strictly larger positive coefficient on every nonempty subset gives $W_3(C)>W_2(C)$. For $C=\varnothing$ the equation would give $7=3W_4(B)$. This excludes the last direction.

In a box with $d$ independent high parameters of scale $H$, a fixed codimension-two affine space contains $O(H^{d-2})$ integer tuples: choose all but two coordinates for a rank-two minor of the defining equations. Its constants can be arbitrary. This establishes the asserted two-power saving for comparable high positions.

## All scales in the registered adjacent problem

For every fixed odd $n\ge5$, write $d=n-1$ after designating an adjacent pair. The number through exponent $X$ that can collide with any finite ordinary support satisfies
$$
 E_n(X)\ll_n \frac{X^{n-2}}{\log\log X}.
$$
On the interior where every independent position is at least $\delta X$, take the common low cutoff $H=\lfloor\delta X\rfloor$. There are at most $m\le 2n/\delta+O_n(1)$ high ordinary marks by the elementary size estimate; there are at least two independent singleton exceptional parameters. In the full-profile construction one can bound the number of affine spaces by $\exp(O(N\log N))$, $N=2^m+2^n$. Indeed there are at most $N^N$ partitions; choosing every block’s merger profile costs at most $N^{2N}$ in product, and choosing representatives or negative terms costs at most another $N^N$. Selecting the ordinary count changes this by at most $m+1$. Choose $\delta=C_n/\log_2\log X$ with $C_n$ sufficiently large, say $16(n+1)$. Then $N\log N=o(\log X)$ and the interior contributes $X^{d-2+o(1)}$.

In the complementary region a parameter is less than $\delta X$. Use the previous global proof’s fixed separation ratio $16(n+1)$ and dyadic top-cluster scale $H$, so its profile-count constants depend only on $n$. If the top cluster contains all parameters, then $H\le\delta X$ and its contribution summed over shells is $O_n((\delta X)^{d-1})$. Otherwise there is a lower parameter of size at most $\delta X$. With $t$ top parameters the lower count is $O_n(H^{d-t-1}\min(H,\delta X))$ and the top count per lower tuple is $O_n(H^{t-1})$. Sum over dyadic $H\le X$: the part below $\delta X$ is $O_n((\delta X)^{d-1})$, and the part above is $O_n(\delta X^{d-1})$ since $d\ge3$. This proves the bound. The stronger adjacent-triple estimate $E_3(X)=O(\sqrt X)$ is in [TripleHundredMillion.md](TripleHundredMillion.md).

The replay checks the slope cases via independent subset-sum enumeration in 576 signed directions and verifies all possible resonant endpoint valuations in 4,450 small triples. The theorem uses the algebra above at every integer slope and offset. [Verifier](verify-two-coordinates.cjs) · [Replay](two-coordinates-check.json)
