# Shifted prime divisors on signed Euler-tree edges

Fix a centre \(0<x<1\). At a squarefree vertex \(n\), put \(d=\varphi(n)-xn\). A positive eligible parent has \(d>0\) and \(A=\varphi(n)/d>P^+(n)\). Its weight is \(W(n)=1/[d\log^2(2A)]\). On adjoining a larger prime \(p\), put \(s=|p-A|\). On either strict side the child's defect magnitude is \(sd\), its scale is \(A'=A(p-1)/s\), and its weight is \(W(n)[\log(2A)/\log(2A')]^2/s\). Require eligibility for positive children. The squarefree ordering gives each child a unique parent.

## A shifted-prime sieve in each interval

Write \(\omega(j)\) for the number of distinct prime divisors. For fixed \(0<v<1\) and any interval of length \(H\ge 4\), uniformly in its position,
\[
 \sum_{p\in I,\ p>H^{1/16}}v^{\omega(p-1)}
 \ll_v H(\log H)^{-(2-v)}. \tag{1}
\]
Only primes are summed. Put \(R=\sqrt H\), \(y=H^{1/16}=R^{1/8}\), and forbid class zero at each prime \(\ell\le y\). Independently at each odd \(\ell\le y\), also forbid class one with probability \(1-v\). Let \(\nu_\ell\) be the number of forbidden classes. The arithmetic large sieve gives an upper bound \(O(H)/J\) for the survivors. Here \(J\) sums \(\prod_{\ell\mid j}\nu_\ell/(\ell-\nu_\ell)\) over squarefree \(j\le R\) supported on these primes. To bound \(J\) below, include each \(\ell\) independently in a random product \(j\) with probability \(\nu_\ell/\ell\). Its expected logarithm is at most \(2\sum_{\ell\le y}\log\ell/\ell\le 2\log y+O(1)\). Hence \(\Pr(j\le R)\ge1/2\) for large \(H\). The normalization of this product law gives \(J\ge\frac12\prod_{\ell\le y}(1-\nu_\ell/\ell)^{-1}\). Increasing the constant covers bounded \(H\).

Averaging the survivor bound yields \(O(H)\prod_{\ell\le y}(1-1/\ell)\prod_{3\le\ell\le y}(1-(1-v)/(\ell-1))\), of size \(O_v(H/(\log H)^{2-v})\) by Mertens. Each prime \(p>y\) survives with probability \(v^{\#\{3\le\ell\le y:\ell\mid p-1\}}\ge v^{\omega(p-1)}\), proving (1). The large-sieve inequality used here is Theorem 16.4 in [Kedlaya's analytic number theory notes](https://kskedlaya.org/ant/chap-largesieve2.html).

## A finite signed weight sector

For \(0\le r<\beta\le1\), restrict to either sign of central landing with
\[
 \exp((\log A)^\beta)\le s\le A/2,\qquad
 \omega(p-1)\le r\log\log A.
\]
Then the sum of child-to-parent weight ratios is \(O_{r,\beta}((\log A)^{-c})\) for some \(c>0\). The claim at \(\beta=1\) is empty with this normalization; it also holds with lower cutoff \(\exp(c_0(\log A)^\beta)\) for any fixed \(c_0>0\), including a nonempty fixed-power window at \(\beta=1\).

Indeed \(A'\gg A\) on these rows. Subdivide the offsets into dyadic shells of length \(H\) and use (1). Dividing by \(H\), summing on both sides and removing the weight \(v^{\omega(p-1)}\) bounds the result by
\[
 O_v\left(v^{-r\log\log A}\sum_{j\ge\lfloor\log_2(\exp(c_0(\log A)^\beta))\rfloor}j^{-(2-v)}\right)
 \ll_{v,c_0}(\log A)^{-\beta(1-v)-r\log v}.
\]
The shell intersects \([A/2,3A/2]\), and its primes exceed \(H^{1/16}\) at large \(A\). Choose \(v=r/\beta\) for \(r>0\); the exponent saving is \(\beta-r+r\log(r/\beta)>0\). For \(r=0\), take \(v=1/2\). Replacing the rank cutoff by \(r\log\log A'\) also works: \(A'\ll A^2\) for \(s\ge1\), so \(\log\log A'\le\log\log A+O(1)\).

Under a finite positive ordinary derivative, the existing W28 annular theorem bounds the sum of eligible parent weights on each \(U<A\le U^2\) by \(O_x(1)\). Take \(U=\exp(2^j)\) and sum the preceding geometric savings. **The total signed weight of this sector is finite**, separately for either sign, including when the rank restriction is on \(\omega(b\varphi(np))\) at a rational \(x=a/b\), since \(p-1\mid\varphi(np)\). Bounded-\(A\) central rows are finite because eligible squarefree parents have \(P^+(n)<A\).

In particular, in each fixed ordinary far-offset exponent bin \(\theta<s_{\log}<1\), where \(s_{\log}=\log s/\log A\) and \(\theta=17/30\), the previous W28 row theorem gives positive limiting signed landing weight on both sides of an ordinary positive derivative. For every fixed \(r<1\), that entire limit must already be carried by children with \(\omega(p-1)>r\log\log A'\). These primes change the observed ratio at the landing itself.

## All positive edges above a quarter at bounded rank

For fixed \(K\) and \(\delta>1/4\), restrict the positive eligible forest to \(\omega(\varphi(n))\le K\). Keep all immediate eligible edges \(n\to np\) with \(p-A\ge\delta\) and \(A\ge A_0(K,\delta)\). If \(\mathcal R\) is the set of vertices with no such incoming edge, then
\[
 \sum_{\mathcal R}W\ \le\ \sum_{\rm forest}W\ \le\ C_{K,\delta}\sum_{\mathcal R}W. \tag{2}
\]
This is unconditional and uniform in the centre and the identities of the supporting primes. The same proof permits the rank of \(b\varphi(n)\) in place of \(\varphi(n)\) for fixed integer \(b\ge1\).

Positive eligibility implies \(p-A<A\), since \(A'=A(p-1)/(p-A)>p\). Thus \(p\le2A\) and \(A'>p>A\). For any \(D\ge4\), the weight ratios of all retained children with \(p-A>D\) sum to \(O_K((\log D)^{-1/2})\). Apply (1) with \(v=1/2\) to dyadic offset intervals and use \(\omega(p-1)\le K\). This argument also covers the offsets between \(A/2\) and \(A\).

Let \(S\) be the prime support of the parent's totient (or \(b\) times its totient). Among the children with \(\delta\le p-A\le D\), call a short edge exceptional when it enlarges \(S\), or when it preserves \(S\) and another short retained child also preserves \(S\). All other short edges preserving \(S\) number at most one per row. Such an edge costs at most \(1/(4\delta)+o_{D,\delta}(1)\) times the parent weight because \(\log(2A')=2\log A+O_{D,\delta}(1)\). Include every long edge among the ordinary edges, whether or not it enlarges \(S\). Choose \(D\), then \(A_0\), to make the ordinary row sum at most \(\lambda W\) for a fixed \(\lambda<1\). All exceptional edges of a row together cost at most \(B_{D,\delta}W\), by integer spacing and \(s\ge\delta\).

There is a uniform bound on the number of exceptional edges on a path. The nested support enlarges at most \(K\) times, including enlargements on long edges. At a stage with fixed \(S\), selection of a crowded short edge requires two distinct positive \(S\)-smooth numbers \(p-1,p'-1\) at integer distance \(1\le j\le\lceil D\rceil\). For a fixed \(j\), division by \(j\) makes these an \(S\cup\{\ell:\ell\mid j\}\)-unit solution of \(X-Y=1\). The unit-equation theorem bounds the number of such solutions by a function only of the rank. Hence there are \(E(K,D)\) possible selected primes in crowded rows at that stage, uniformly in \(S\). The chosen primes strictly increase on the path, and there are at most \(K+1\) stages. Therefore \(N=K+(K+1)E(K,D)\) bounds the exceptional-edge count per path.

Sum paths starting at any root, grouped by their number \(j\le N\) of exceptional edges. The \(j+1\) intervening ordinary runs have geometric sums at most \(1/(1-\lambda)\) each, and the \(j\) exceptional rows cost at most \(B_{D,\delta}\) each. The total multiplier is at most \(\sum_{j=0}^N B_{D,\delta}^j(1-\lambda)^{-j-1}\). Unique arithmetic ancestry and nonnegative weights prove (2). This extends the earlier support-free pruning on \(1/2\le p-A\le64\) in the rank-bounded forest. At rational centres \(p-A=k_{np}/k_n\) for positive \(k_n=b\varphi(n)-an\). Taking any \(\delta>1/4\) leaves incoming edges with this ratio below \(\delta\), as well as roots with an ineligible parent. All statements allow unrestricted exponents on the support.

## A separate finite sector for signed defects

For a nonattained rational \(x=a/b\), fix a finite prime set \(\Sigma\). Consider increasing-prime edges for which **all** prime factors of \(b\varphi(np)\), \(|k_n|\) and \(|k_{np}|\) lie in \(\Sigma\). Apart from the exact positive unit-offset case \(p=A+1\), there are only finitely many edges, including all negative landings subject to this condition. In fact \(p-1,A=b\varphi(n)/k_n\), and the signed \(u=k_{np}/k_n=p-A\) are nonzero rational \(\Sigma\)-units, and
\[
 -(p-1)+A+u=1.
\]
The only possible vanishing two-term subsums require \(A=p-1\), \(u=p-1\), or \(A+u=0\). The first gives \(u=1\). The second gives \(A=1\), impossible at \(x>0\). The algebra uses the signed \(A=\varphi(n)/(\varphi(n)-xn)\), which is also defined when the parent is already below the centre. The last gives \(p=0\). Away from the unit case these are nondegenerate solutions in a finite-rank multiplicative group, hence finite. Each possible \(p\) admits only finitely many squarefree parents with \(P^+(n)<p\). For either use of the unit theorem see [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04).

Consequently the total signed weight converges if \(b\varphi(m)\) and all the integer defects of the successive prefixes of \(m\), starting with \(k_1=b-a\), have prime factors in one fixed finite \(\Sigma\). Parent and child meet the preceding theorem at every edge, since earlier totients divide the final totient. There are finitely many individual nonunit edges in the entire tree for this \(\Sigma\). Each node has at most one exact unit continuation, which requires \(p=A+1\), hence \(A\) is an integer at least two. Its child scale is \(A^2\), its defect is unchanged, and its weight ratio is at most \(4/9\). The tree is covered by the unit chains starting at the root and the heads of the finitely many nonunit edges. Their weight sums converge. This covers positive eligible vertices and strict first negative crossings of large scale; any finite exceptional zero-log denominator in a more general weight convention is omitted.

There is also a uniform diversity condition when the identities of the history primes can change. Let \(s\) be the size of the union of the prime supports of \(b\varphi(m)\) and all the prefix defects. By the explicit bound in Theorem 1.1 of Evertse–Schlickewei–Schmidt, the number \(j\) of nonunit edges on this path is at most \(\exp(18^9(3s+1))\). Indeed the rational unit group in each of the three coordinates has rank at most \(s\), and the successive primes strictly increase, so the nonunit triples are distinct. In particular \(s\ge(\log j/18^9-1)/3\) when \(j\ge1\). This bound counts genuine changes in the defect, excluding exact unit continuations.

## Exact closure when the history alphabet moves

Fix a nonattained rational \(x=a/b\). There exists a sequence of squarefree prefixes with ratios tending to \(x\) whose history supports have bounded size if and only if there is a finite squarefree prefix \(n\) and an even integer \(A\ge2\) with
\[
 x=\frac{\varphi(n)}n(1-1/A),\qquad A+1>P^+(n),\qquad A^{2^i}+1\ \text{prime for all }i\ge0 .
\]
On the left the supporting primes themselves may depend on the prefix. For a specified cardinal bound \(K\), the equivalence holds with the additional requirement on the right that the history support of \(n\), together with the primes dividing \(A\), has size at most \(K\).

For the forward implication, every active prime \(p\) along the approximating samples has \(\omega(p-1)\le K\). This deterministic set \(\mathcal P_K\) has \(\sum_{p\in\mathcal P_K}1/p<\infty\) by (1) with \(v=1/2\) on \([H,2H]\) and dyadic summation. Thus the Euler products over arbitrary subsets of \(\mathcal P_K\) have uniformly vanishing logarithmic tails. Extract a diagonal subsequence on which each prime's membership settles. The limiting prime subset has product \(x\); nonattainment makes it infinite. Each finite initial segment of this limiting subset eventually equals the corresponding prefix of the approximants. Consequently the union of prime supports of *all* its prefix defects and its totient factors has size at most \(K\): these finite initial unions increase and all have size at most \(K\). For this fixed union there are only finitely many nonunit transitions, as proved above. Beyond them the increasing primes are exactly \(A+1,A^2+1,A^4+1,\ldots\). The first prime gives integrality of \(A\), and its primality forces \(A\) even since \(A>1\). The definition of \(A\) gives the displayed value of \(x\).

Conversely adjoin these primes in order. The defects stay fixed and the numerator prime support increases only by primes dividing \(A\). The factor for the first \(h\) new primes is \((1-A^{-1})/(1-A^{-2^h})\), tending to \(1-A^{-1}\). This proves both versions of the equivalence. In particular, whenever no such actual prime ray represents \(x\), for each \(K\) there is a neighbourhood of \(x\) containing no ratio from the entire rank-\(\le K\) history sector. This is a pointwise arithmetic obstruction independent of a derivative assumption. No existence or nonexistence of such an infinite prime ray is presumed.

The remaining rank-bounded roots in (2) can still carry mass, as can unrestricted growing-rank configurations. The estimates give no contradiction at a general rational centre.
