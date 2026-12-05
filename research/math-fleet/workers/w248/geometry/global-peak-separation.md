# Mixed central strict local maxima can precede every global peak by arbitrarily many layers

The registered spheres are the exact word-metric spheres of the four reduced generators (S,S^{-1},T,T^{-1}) in (G_n=\mathrm{SL}_2(\mathbb Z/n\mathbb Z)) for (n\ge2). Write (g_d(n)) for their sizes. Suppose (U_0=0,U_1=1,U_{k+1}=11U_k-U_{k-1}), (n_k=3U_k), and (u_k=U_k-U_{k-1}). The W248 central-distance calculation identifies (u_k I) as a strict local maximum of distance exactly (8k) for (k\ge2). The result below locates every sphere of maximum cardinality strictly beyond (9k) for (k\ge36). In particular, the gap from this local maximum to every global peak of the distance histogram tends to infinity.

## An elementary diameter bound

For (n\ge3), every matrix in (G_n) has word length at most (6\lfloor n/2\rfloor+5). Let the first column be ((a,c)^t). For each prime (p\mid n), choose (k_p\bmod p) with (a+k_p c\not\equiv0\pmod p). When (c\equiv0\pmod p), primitivity gives (a\not\equiv0\pmod p). Otherwise exactly one residue is forbidden. The Chinese remainder theorem gives a residue (k\bmod n) meeting all these conditions, so (v=a+kc) is a unit.

Left multiply by (T^k) and denote the new upper-right entry by (w). Left multiplication by (L^{-c/v}), where (L^t=ST^{-t}S^{-1}), zeros the lower-left entry. The determinant condition makes the new lower-right entry (v^{-1}). Left multiplication by (T^{-wv}) then gives (D(v)=\operatorname{diag}(v,v^{-1})). A direct multiplication gives
\[
D(v)=T^v L^{-v^{-1}}T^vS.
\]
Each residue used as a translation exponent admits an integral representative of absolute value at most (\lfloor n/2\rfloor). The elimination costs at most (3\lfloor n/2\rfloor+2); the diagonal spelling costs at most (3\lfloor n/2\rfloor+3). The generating set is symmetric, so reversal of the three elimination operations yields the asserted upper bound for the original matrix. This also proves that every group element is reachable.

## Some sphere is at least quadratic

The first column is primitive and has (n^2\prod_{p\mid n}(1-p^{-2})) possibilities, by the Chinese remainder theorem or inclusion–exclusion. The map ((b,d)\mapsto ad-cb) is surjective from the two-dimensional residue module to the residue ring and has kernel of size (n). Thus there are (n) determinant-one completions of every primitive column and
\[
|G_n|=n^3\prod_{p\mid n}(1-p^{-2})>n^3/2.
\]
Indeed all factors are positive and less than one, and the product over the primes dividing (n) dominates the product over all (j=2,\ldots,n), which telescopes to ((n+1)/(2n)>1/2). The diameter estimate gives at most (3n+6\le5n) nonempty spheres. At least one sphere therefore has cardinality strictly greater than (n^2/10).

## An upper bound for every early sphere

Put (r=13/8), so (r^2>r+1). In the integral projective modular group the sphere sizes for (s,t,t^{-1}) start (1,3,6,10) and obey (h_j=h_{j-1}+h_{j-2}) for (j\ge4). The predecessor's Bass–Serre calculation obtains this from the two entrance edges of each new hexagon, whose minima increase by one and two. The resulting growth series is ((1+2x+2x^2+x^3)/(1-x-x^2)). The four initial values and induction give (h_j\le4r^j). The integral projective ball thus has size less than (4r^{d+1}/(r-1)). The original integral group has two lifts of each projective matrix. Every finite word lifts letter-for-letter to an integral word of the same length, giving
\[
|B_{G_n}(d)| < \frac{8r}{r-1}r^d = \frac{104}{5}r^d <21r^d .
\]
This is an all-moduli bound and imposes no congruence injectivity condition. [Predecessor's full tree-of-hexagons calculation](https://github.com/tharunekam/math-work/blob/277cef904c4ba684cc930a297acf6683f4d8746f/research/math-fleet/workers/w03/runs/20261203T1025Z-mo515077/theory/STRUCTURE.md)

## Comparison along the exact central-distance family

The integers (U_k) are nondecreasing, and (U_{k+1}=11U_k-U_{k-1}\ge10U_k) for (k\ge1). Hence (n_k\ge3\cdot10^{k-1}). Exact integer comparisons give (13^9<80\cdot8^9) and (3\cdot5^{36}>7000\cdot4^{36}). For every (k\ge36),
\[
21r^{9k} < 21\,80^k
< \frac{9}{1000}\,100^k
\le \frac{n_k^2}{10}.
\]
The second strict inequality uses ((5/4)^k>7000/3). Every sphere of radius at most (9k) has cardinality at most that of the radius-(9k) ball. The quadratic lower bound produces a strictly larger sphere, and hence every global peak lies after (9k). Its distance from the marked local maximum at radius (8k) is at least (k+1).

The result resolves an obstruction to strategies that identify a global peak using the position of a central local maximum. The question of whether the sequence of sphere cardinalities can rise after an earlier decline remains open. The argument compares early spheres with a later largest sphere; it does not assert increasing slopes throughout the intervening radii.
