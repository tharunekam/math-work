# A square-root deficit for diameter matchings in a counterexample

Let $S$ be a set of $n=2d+2$ planar sites with $d$ distinct positive distances. Suppose its diameter graph consists of a matching of size $k\ge2$ and isolated sites. Write $e=d-k$. Then $e\ge0$, and, putting
\[
  C=34e+3,\qquad L=2\left\lceil\exp(3\cdot24^{12})\right\rceil+20 ,
\]
one has
\[
                 n\le 2C-1+2L(2C)(2C-1).
\]
In particular $d-k=\Omega(\sqrt n)$ as $n$ tends to infinity along any such examples. The inequality alone permits $k$ to be a fixed fraction of $d$ or much smaller. Its explicit absolute constant is very large.

## An elementary rotation theorem

More generally let a planar set have the indicated matching and at most $d$ lengths, with arbitrary cardinality. Write the $2k$ exposed endpoints $p_0,\ldots,p_{2k-1}$ counterclockwise, extending by $p_{i+2k}=p_i$. As shown directly in the first section of [the companion proof](near_saturation.md), the partner of $p_i$ is $p_{i+k}$ and extending either end of an oriented interval of length less than $k$ strictly increases the chord length. These facts use diameter maximality and the matching assumption.

Give each available positive length its increasing rank in the full palette, and assign rank zero to zero distance. For an oriented interval of $t$ boundary steps, $0\le t\le k$, let its offset be the rank of its chord minus $t$. Offsets are nonnegative and at most $e$, as a nested chain from an empty interval to a diameter has $k$ strictly increasing positive lengths ending at the largest rank. Offsets do not decrease under one-step extensions of these intervals. Empty intervals are allowed in this statement.

Let $T_i$ be the unique orientation-preserving Euclidean isometry that takes the ordered diameter endpoints $(p_i,p_{i+k})$ to $(p_{i+1},p_{i+1+k})$. The consecutive diameter lines are distinct and cross, so $T_i$ is a nonidentity rotation. Also $T_{i+k}=T_i$ by reversing both pairs.

For $0\le i\le j\le k$ consider four arrays, with $t=j-i$. The first two record the offsets of the chords joining $p_i$ to $p_j$, and $p_{i+k}$ to $p_{j+k}$, at step $t$. The last two record $e$ minus the offset of the chords joining $p_j$ to $p_{i+k}$, and $p_{j+k}$ to $p_{i+2k}$, at step $k-t$. Each array $f(i,j)$ takes integer values in $[0,e]$, is nondecreasing in $j$, and is nonincreasing in $i$. Indeed, extension of $[i,j]$ enlarges the first two index intervals and shrinks the last two. At $t=0,k$ the conventions on zero chords and diameters give the same monotonicity.

For $0\le i<j<k$, equality of all four array entries between $(i,j)$ and $(i+1,j+1)$ guarantees $T_i=T_j$. The four cross-distances between two ordered diameter pairs are the same after shifting both indices, because the steps are unchanged. Once $T_i$ has mapped the first ordered pair, each of the other two endpoints is specified by its distances to the image pair and its side of their oriented line. The cyclic order $p_i,p_j,p_{i+k},p_{j+k}$ is preserved after the shift, so it specifies the same two strict sides. Thus $T_i$ takes the other ordered diameter pair to its successor too.

For a single array the triangle inequality through $(i,j+1)$ gives
\[
 \sum_{0\le i<j<k}|f(i,j)-f(i+1,j+1)|
 \le\sum_{i<j<k}\big(f(i,j+1)-f(i,j)\big)
  +\sum_{i<j<k}\big(f(i,j+1)-f(i+1,j+1)\big)
 \le 2(k-1)e .
\]
The first sum telescopes separately within each of $k-1$ rows and the second within each of $k-1$ columns. Integrality and the four-array implication now bound the number of unordered pairs $i,j$ with $T_i\ne T_j$ by $8(k-1)e$. If $M$ is the multiplicity of the most frequent rotation and $m_u$ are the multiplicities of all different rotations, the same number is
\[
  (k^2-\textstyle\sum_u m_u^2)/2\ge k(k-M)/2.
\]
Consequently one rotation $T$ agrees with all but at most $16e$ of the $k$ local rotations.

In the full $2k$-vertex cycle, at most $32e$ transitions differ from $T$. Deleting those transitions leaves at most $\max(1,32e)$ paths or one entire cycle. The vertices in each component lie in one orbit of $T$. In coordinates with the center at zero, these are subsets of sets $\alpha\langle\zeta\rangle$ for one fixed unit number $\zeta$ and component-dependent $\alpha$. Any nonendpoint site can be counted as one additional singleton orbit. When $n=2d+2$, there are $2e+2$ nonendpoints. Thus all nonzero sites lie on at most $C=34e+3$ such orbit sets, which we may partition into disjoint samples. The site at the center, if present, is the only site omitted. This common one-generator structure is the geometric input.

## Intersection bound for two orbit samples

A site of radius $r>0$ pinning a sample on radius $s>0$ gives squared lengths of the form
\[
 r^2+s^2+bX+\bar b X^{-1},\qquad |b|=rs,\quad X\in\langle\zeta\rangle.
\]
The coefficient contains the fixed angular phase of the pin and the sample. Two such formulas with different *unordered* radius pairs have at most $L$ common values, independently of their phases and the number of phases elsewhere. We include the justification to clarify why the rank in $L$ is absolute.

After equating the expressions the four nonzero terms have the form $aX,bX^{-1},cY,fY^{-1}$, with $X,Y$ in the same cyclic group, and their sum is a constant $h$. If $h\ne0$, divide by $h$. The four-tuple is in a group of rank at most two. The number of solutions with no vanishing subsum is at most $B=\lceil\exp(3\cdot24^{12})\rceil$ by Evertse, Schlickewei and Schmidt's Theorem 1.1. The tuple determines $X,Y$. A vanishing three-term subsum fixes the remaining term, hence one variable, and leaves at most two choices for the other, for at most eight across the four triples. A same-variable vanishing pair fixes that variable up to two choices and leaves at most two for the other, giving at most eight across both types. A mixed vanishing pair fixes one signed variable as a multiple of the other; the remaining two monomials are multiples of the inverse of that variable, and their sum is $h\ne0$. This contributes at most one solution for each of the four mixed pairs. Singletons never vanish. [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604)

When $h=0$, the two pairs $(r,s),(r',s')$ have $r^2+s^2=r'^2+s'^2$. Their products differ, since sum and product of the two squared radii would otherwise identify the unordered pair. Hence a mixed pair cannot cancel by its unequal term magnitudes on the unit circle. A vanishing proper subsum can only be two complementary same-variable pairs, giving at most four choices of $(X,Y)$. For a solution with no proper vanishing subsum, divide the first three terms by the negative fourth term. The resulting three-tuple has entries $XY,X^{-1}Y,Y^2$ up to constant coefficients in the equation, lies in a group of rank at most two, and solves a nondegenerate unit equation. Each tuple has at most two possible preimage pairs. The same theorem bounds these by $2B$ physical pairs. Both branches give at most $L=2B+20$ common values. This is the rank-one form of the [earlier palette intersection argument](../../multiplicative_rank/proof.md).

## Counting enough distances from the orbit structure

Write $n'$ for the number of nonzero sites, so $n'\ge n-1$, and partition these sites into their $g\le C$ occupied positive radii with cardinalities $h_1,\ldots,h_g$. If $g=1$, there are at least $\lfloor n'/2\rfloor$ chord lengths on their circle by pinning one site. If the center is absent this proves the conjectured bound. If the center is present, $n'=n-1$ is odd, say $2a+1$, and only the possibility of exactly $a$ total distances needs attention. The circular difference set of the $2a+1$ angles then contains at most $2a+1$ elements including zero and includes a translate of the whole set at each angle, so has exactly $2a+1$. All those translates coincide, hence their differences form a group: after translating one angle to zero, each translate of the angle set by the negative of any angle equals the angle set itself. It is a regular odd polygon, whose radius does not occur among its chords, as a radius chord subtends $\pm\pi/3$ and requires a grid order divisible by six. The center makes at least $a+1$ distances, a contradiction. Thus $g\ge2$.

On each radius choose one site as a pin and count its positive squared lengths to the other sites of that radius. The lengths on a radius of population $h_i$ contribute at least $\lfloor h_i/2\rfloor$ elements to its own palette since each positive length occurs at most twice from its pin. Also choose one site $w$ in a least-populated layer $b$. For every $i\ne b$ take the separate cross palette of squared lengths from $w$ to the $i$-th layer, which has at least $\lceil h_i/2\rceil$ elements. The resulting $2g-1$ palettes have different unordered radius pairs, either $\{r_i,r_i\}$ or $\{r_b,r_i\}$ with $i\ne b$.

Each of these palettes is a union of at most one formula per orbit sample in its target radius. Across all the palettes this requires at most $2C$ formulas. Pairwise intersection losses between distinct palettes in the union bound therefore sum to at most $L\binom{2C}{2}$, by the preceding intersection result applied to each eligible pair of formulas. No estimate is used between formulas within a single palette. We obtain
\[
 2d\ \ge\ n'-g+(n'-h_b)-2L\binom{2C}{2}
 \ \ge\ \tfrac32(n-1)-C-L(2C)(2C-1),
\]
since $h_b\le n'/2$. Substituting $2d=n-2$ proves $n\le 2C-1+2L(2C)(2C-1)$.

The elementary rotation theorem applies independently of the global-distance conjecture. The final square-root deficit uses the published unit-equation bound. It does not exclude a matching with many isolated sites, nor cover diameter graphs with a cycle or with adjacent edges.
