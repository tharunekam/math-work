# Endpoint-only interval basis and sharp linear dependence on diameter

The positive-buffer and integral-rigidity conclusions of [TrueIntervalBasisAndFreimanRigidity.md](TrueIntervalBasisAndFreimanRigidity.md) hold for a single finite endpoint-critical block, with an order linear in its diameter coefficient. Fix $h\ge2$ and $D\ge1$. For any $n$-point integer $B_h$ set of diameter at most $Dn^h$, $n\ge2$, translate and divide the differences by their gcd. Write $A$ for the resulting primitive set and $T=\max A$. Then, with
$$k=\left\lceil2(h+1)h!D\right\rceil,\qquad t=2hk,$$
one has
$$hkT+[0,T]\subset tA.$$
In particular a single buffer of $t$ true sites connects any two physically equal, equal-length words by replacements of order $t+1$. The universal group with these relations is precisely the degree-and-coordinate lattice $\mathbb Z^2$. The secant stability inequality in the earlier note has constant one at order $t+1$. This statement uses only the diameter of the finite block. The elementary prefix-density proof in that note continues to give a fixed offset for all prefixes of one infinite row.

## Projection to the largest-site modulus

For $T=1$ the conclusion follows directly from $0,1\in A$. Otherwise consider $S=hA\bmod T$ in $\mathbb Z/T\mathbb Z$. It contains zero and generates the whole group, because $A$ is primitive, $0\in A$, and $A\subset hA$. Physical $h$-sums lie in $[0,hT]$, with at most $h+1$ per residue. The $B_h$ count therefore gives
$$\alpha=\frac{|S|}{T}\ge\frac{\binom{n+h-1}{h}}{(h+1)T}\ge\frac1{(h+1)h!D}.$$

For any finite abelian group $G$, a generating subset $S\ni0$ of density $\alpha$ obeys $kS=G$ for every $k\ge2/\alpha$. If $kS$ is proper, quotient by its stabilizer $H$. The image of $kS$ is aperiodic, hence so is the image of each intermediate $jS$ for $1\le j\le k$ (any of its periods remains a period after adding $(k-j)S$). Kneser's addition theorem in the quotient gives $|kS/H|\ge k(|S/H|-1)+1$. The image of $S$ has at least two elements since it contains zero and generates this nontrivial quotient. Consequently $|kS|\ge k|S|/2$, contradicting properness. The input here is the standard finite-set form of [Kneser's addition theorem](https://arxiv.org/abs/1303.3539). Classical sharp results on long intervals in dense iterated integer sumsets are due to [Lev](https://arxiv.org/abs/0806.4580).

For every $0\le r<T$, choose a lift $r+jT$ in $khA$. Its integer coefficient satisfies $0\le j\le kh$. Append $kh-j$ copies of the largest true site $T$ and pad with zeros. This represents $khT+r$ using exactly $2kh$ true sites. The top endpoint $khT+T$ is a sum of $kh+1\le2kh$ copies of $T$, followed by zero padding. All claims about the carry, the integral relation lattice, and the secant follow with $\sigma=khT$.

More generally the $B_h$ condition enters only through the density of $hA\bmod T$. For an arbitrary primitive set $A$ containing $0,T$ the same proof takes $k=\lceil2T/|hA\bmod T|\rceil$.

## Linear order is necessary

Take a finite $B_h$ set $B$ containing 0 and some nonzero site, with $|B|=m$ and diameter $O_h(m^h)$. Such sets exist with unbounded $m$, for example by the carry-free moment construction in [FiniteGrowthGraphRigidity.md](FiniteGrowthGraphRigidity.md). For any integer $v>h$, the set
$$A=vB\cup\{1\}$$
is primitive and $B_h$: reduction modulo $v$ fixes the number of copies of the exceptional site in any $h$-sum. The remaining multisets agree by $B_h$ and zero padding. Its diameter coefficient is $\Theta_h(v)$, the lower bound following from the elementary $h$-sum count on $B$.

If $s<v$, a physical $s$-sum determines its number of copies of $1$ exactly, by the same residue test. The marking equal to one at $1$ and zero on $vB$ preserves every physical $s$-sum and is non-affine. Thus the unsigned relation order required for universal affine rigidity is $\Omega_h(D)$ in general. Also $sA$ occupies at most $s+1$ residues modulo $v$; a full interval of at least $v$ consecutive integers needs $s\ge v-1$. Both linear dependences above are sharp up to constants depending on $h$.

## A quantitative consequence on rows capped through all ranks

For the graph of $(a,a^d)$ with $d\ge2$, apply the endpoint bound separately on every prefix satisfying $a_i\le Di^h$ and having first site zero. Gcd normalization on a prefix only rescales the physical coordinate, so the genuine signed records produced by the secant inequality remain valid in the original graph. A site at a fixed intermediate rank proportion witnesses a deviation comparable to $a_m^d$ as in [QuadraticGraphLacunaryDefects.md](QuadraticGraphLacunaryDefects.md). The range of all order-$s=t+1$ marked sums on that prefix is $O_{h,D}(a_m^d)$. Geometric prefixes therefore provide $L\gg\log n$ superincreasing heights in $sG-sG$, without an auxiliary point. The same reasoning works for the rank marking $j-1$ with natural height scale $m$.

Taking $r$ fixed, adding a vertical subset sum to a labelled physical $h$-sum gives $|(sr+h)G-srG|\ge\binom Lr|hG|$. The Ruzsa triangle and Plünnecke estimates in the earlier note give $K^{sr+2h}\ge\sqrt{\binom Lr}$ for $K=|(h+1)G|/|hG|$. In particular the power and rank conclusions hold for every $\beta<1/(2(t+1))$ in the factor $(\log n)^\beta$ at the first nonunique order. The divergence step uses the prefix condition even though the interval basis itself needs only one endpoint.
