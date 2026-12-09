# A logarithmic lower bound for generic positive holding paths

For all sufficiently large integers $k$, there is a rational positive mixture of paths of length exactly $k$, each holding factor $(1-\alpha u)^{-1}$ with $0<\alpha<1$, whose numerator has at least $c k\log k$ **simple** zeros strictly inside $|u|<1$. The mixture can have precisely $M=k(k+1)/2$ distinct simple pivot poles and numerator degree $N=k(k-1)/2$, with no common factors. Its pivot list even satisfies the coarse endpoint count
$$
 \#\{\alpha:1-\alpha\le t\}=O(k+k^2t\log(2k)).
$$
These are constructed path mixtures. Their scales and transition weights are freely chosen, without imposing the matching queue or its exact triangular pivot grid. This shows why a uniform $o(k\log k)$ bound requires information beyond the generic path structure, degrees and coarse endpoint count used in the [localized Jensen argument](CLOSED_DISK_LOCAL_JENSEN.md). It leaves the matching nonvanishing conjecture open.

## A pair of competing scales

Put $q=32$, $s_j=q^{2j}/k$ for $0\le j\le J=\lfloor\log_{q^2}(k/8)\rfloor$, and $x=1-u$. First use
$$
 F(u)=c_k\sum_{j=0}^J \left(\frac{\sqrt{s_j}}{x+s_j}\right)^k,
$$
where the positive $c_k$ normalizes $F(0)=1$. This is a mixture with scales $\alpha_j=1/(1+s_j)$ repeated $k$ times along path $j$, and probabilities proportional to $[\sqrt{s_j}/(1+s_j)]^k$. These probabilities are rational: the factor $k^{-k/2}$ cancels on normalization.

Fix $0\le j<J$, substitute $x=qs_j z$, and discard the common positive factor $s_j^{-k/2}$. The term indexed by $j+d$ becomes $f_d(z)^k$ for
$$
 f_d(z)=\frac{q^d}{qz+q^{2d}},\qquad
 f_0=1/(1+qz),\qquad f_1=1/(z+q).
$$
Divide by $f_1^k$ and use $v=(z+q)/(1+qz)$, with inverse $z=(q-v)/(qv-1)$. The two adjacent terms now give $1+v^k$.

Let $\omega^k=-1$ with $|\arg\omega|\le\pi/3$. On the closed disk $|v-\omega|\le1/(4k)$, $k\ge4$, we have $1/2\le|z|\le2$ and $\Re z>1/4$. Indeed $|z(\omega)|=1$ and
$$
 \Re z(\omega)
 =\frac{(q^2+1)\Re\omega-2q}{q^2+1-2q\Re\omega}
 \ge\frac{(q^2+1)/2-2q}{q^2+1}>2/5.
$$
The displacement $|z(v)-z(\omega)|$ is $(q^2-1)|v-\omega|/(|qv-1||q\omega-1|)<2|v-\omega|\le1/8$. In this region all terms are analytic. For $d\le-1$, $|qz+q^{2d}|\ge q|z|$ by the real-part bound, and $|f_d/f_1|\le3q^d$. For $d\ge2$, the same denominator has modulus at least $q^{2d}$ and $|f_d/f_1|\le2q^{1-d}$. Consequently the sum of the moduli of every remaining normalized term is at most
$$
 \frac{2(3/q)^k}{1-q^{-k}}<1/6.
$$
On $|v-\omega|=1/(4k)$ write $v=\omega(1+\eta)$. The linear term of $(1+\eta)^k-1$ has modulus $1/4$, while the higher terms sum in modulus to at most $\sum_{h\ge2}(1/4)^h=1/12$. Thus $|1+v^k|\ge1/6$ on that circle. Rouché gives exactly one zero of $F$ in its image under the inverse change of variables, counted with multiplicity. The other $k$-th roots of $-1$ are farther than $2/(4k)$ from $\omega$ by their exact separation $2\sin(\pi/k)\ge4/k$.

## Position and count

At each of the resulting zeros, $qs_j\le1/(8q)$ and $|z|\le2$, $\Re z>1/4$. Hence $qs_j|z|^2<2\Re z$, giving $|u|=|1-qs_j z|<1$. The same strict condition holds on the entire closed Rouché region. Different $j$ have disjoint $x$-modulus bands $[qs_j/2,2qs_j]$, and the disks for distinct $\omega$ at a fixed $j$ are disjoint. The eligible arc contains at least $k/3-1\ge k/4$ roots for $k\ge12$. Since $J$ grows as a positive constant times $\log k$, the constructed transform has at least $Jk/4$ distinct simple interior zeros.

## Prescribing the exact degrees and removing all repeated poles

In the first construction each of the $J+1$ poles has order $k$ because only its own path is singular there. The reduced denominator degree is $D_0=k(J+1)$. At infinity the leading coefficient of $u^{-k}$ in $F(u)$ is nonzero: every positive-weight path contributes the same sign $(-1)^k$ times a positive quantity. Thus the numerator degree is exactly $D_0-k$.

At each fixed $k$, replace the $k$ identical holding scales on each path by $k$ distinct rational scales arbitrarily close to it, keeping all $D_0$ scales pairwise distinct and in $(0,1)$. They may all be chosen with $1-\alpha>1/(2k)$ since the original deficit is at least $1/(k+1)$. The finite family of Rouché contours is compact, contained strictly in $|u|<1$, and has strictly positive minimum modulus for the unperturbed transform. Uniform convergence on these contours under scale perturbation preserves the single zero inside each by Rouché. Each original path now has $k$ exclusive, simple, uncancelled poles.

For large $k$, $D_0\le M$. Add $M-D_0$ further distinct rational scales in $(1/4,1/2)$, disjoint from the previous ones. Partition them into groups of size $k$ and at most one remaining group of size $1\le r<k$. Give each group one new length-$k$ path, using $k-r$ distinct old scales in the last path if required. Assign arbitrarily small positive rational weights to the new paths and normalize. Every new pivot is used by precisely one path, so it remains a genuine simple pole. The finitely many old residues are nonzero before this change and remain nonzero for sufficiently small new weights. The strictly positive contour gaps likewise persist. This yields exactly $M$ simple poles, and the common length-$k$ behavior at infinity gives numerator degree $M-k=N$ with no cancellations. Optional filler groups of size zero introduce no path.

For $t<1/(2k)$ no pivots are counted. Before $t$ reaches $1/2$ there are at most $D_0=O(k\log k)$ old pivots, bounded by $O(k^2t\log k)$ whenever $t\ge1/(2k)$. For larger $t$ the full degree is $O(k^2t)$. Thus the coarse near-unit pivot estimate also survives with absolute constants. The obstruction already holds with ordinary rational positive coefficients and without repeated pivots or artificial polynomial factors.
