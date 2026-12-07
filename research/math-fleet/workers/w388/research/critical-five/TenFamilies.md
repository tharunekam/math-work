# Ten disjoint families of four-prime replacements

For the support of primes congruent to 2 or 3 modulo five, the construction in [SecondSwitch.md](SecondSwitch.md) gives

$$
\liminf_{x\to\infty} Y_P(x)/x\ \geq\ 264077/600000.
$$

The added term over $11/25$ is $77/600000$. This paper argument applies the same prime-forms theorem as [ExplicitSecond.md](ExplicitSecond.md) to a larger rectangle, then uses disjoint representatives in rank three. The mathematical inputs are Green and Tao’s unconditional complexity-two prime asymptotic and Aharoni and Haxell’s matching theorem. The finite progression sets and all numerical margins are checked by the accompanying exact-arithmetic script. [Green and Tao, Corollary 1.7](https://annals.math.princeton.edu/2010/171-3/p08) · [Aharoni and Haxell, Corollary 1.2](https://doi.org/10.1002/1097-0118(200010)35:2%3C83::AID-JGT2%3E3.0.CO;2-V)

## Separating the ten families

Let $p/x\in(.058,.065)$ and $a/x\in(.95,1)$, and use $b=a-10p$ and $c=30p-a$. Thus $b/x\in(.30,.42)$ and $c/x\in(.74,1)$. Require $p,c$ to equal 2 modulo five and $a,b$ to equal 3 modulo five. For each $i=0,\ldots,9$ impose the following four named classes modulo 101.

$$
a_i=2+i,\quad c_i=-1+10i,\quad p_i=(a_i+c_i)/30,\quad b_i=(2a_i-c_i)/3.
$$

Each list consists of ten distinct nonzero classes. The roles $a,c$ have different modulo-five classes, and the other role pairs have disjoint real intervals. Consequently all ten families of four-prime replacements are vertex-disjoint across programs. For height below $1.102x$ the small payer has positive cofactor below 19. The retained rows at $2,3,7,13,17$ protect every allowed nonunit cofactor other than 11. The same six-site redistribution from the previous construction therefore applies.

## Keeping the main prime triples

Write $A=\{a_i\}$ and $C=\{c_i\}$. Their full sumset is every nonzero class modulo 101, since the integers $1+i+10j$ for $0\le i,j<10$ are exactly $1,\ldots,100$. For a main payer, write $t=10p\bmod101$. The case $t=0$ is absent for sufficiently large $x$. Of the 99 possible nonzero recipient classes $q\ne t$, exclude $q\in C$ and $t-q\in A$. At least one viable class belongs to both exclusions, by the sumset calculation. Thus at least 80 classes remain for each payer class.

For each fixed payer class the joint prime-forms asymptotic gives its original degree times its feasible fraction, at least $80/99$. The shared-payer second moment scales by the square of this same fraction, since the two private classes are independently summed conditional on the payer. In the thin link band of [SwitchSaturation.md](SwitchSaturation.md), remove the $o(x/\log x)$ exceptional recipients whose degrees exceed $.401D$, where $D$ is the previous unthinned payer degree. The degree-square estimate makes their incident edge loss $o(x^2/\log^3 x)$. Remove the $o(x/\log x)$ exceptional payers to recover a remaining minimum degree $.804D$. Here $.804<80/99$ and $.804>2(.401)$. The bipartite link argument therefore matches all remaining payers. The main thin band around $5p$ lies above $.42x$ for a sufficiently small fixed thickness, so secondary $b$ vertices require no exclusion from the main recipients.

## Matching almost every secondary payer

Work within one fixed set of four modulo-505 classes. Put $U=.007$, $V=.05$ for the two rectangle widths. The limiting slice length at a payer is exactly $V$. At a recipient $a,b,c$ the maximal slice lengths are respectively $U,\min(U,V/10),\min(U,V/30)$. Relative to $V$ they are $.14,.10,1/30$. These ratios are valid for degrees because all four vertex classes have the same prime density and their parameter changes are unimodular. Uniform conditional local fibers and the fixed-modulus progression factors are computed in [ExplicitSecond.md](ExplicitSecond.md).

For clarity, let $D_2$ be the mean degree in the payer class. At each of the four roles, the first moment with continuous weight in the shared coordinate and the degree-square moment give mean-square convergence to $D_2$ times the normalized slice at that coordinate, in units $D_2^2 x/\log x$. To get the weighted first moment, approximate the piecewise linear slice function by upper and lower step functions over a fixed mesh, apply the prime-forms estimate on each rectangle piece, then refine the mesh. The unweighted second moment is the integral of the squared slice with precisely the constant predicted by the mean. The diagonal common-edge terms are lower order. This proves that all but $o(x/\log x)$ vertices satisfy the asserted pointwise margins and that these exceptional vertices contribute $o(D_2 x/\log x)$ incident edges.

Remove recipients above $.146D_2,.106D_2,.04D_2$ in their three roles. Delete payers whose remaining degree is below $.96D_2$. The total count of lost payers is $o(x/\log x)$. For any nonempty set $S$ of retained payers, the union of their three-uniform recipient links contains at least $.96D_2|S|$ edges. A triple of recipient primes determines its payer, so incidences from different payers are counted as different edges. Greedily taking one triple deletes at most $(.146+.106+.04)D_2=.292D_2$ incident triples. There is consequently a recipient matching of size at least $.96|S|/.292>3(|S|-1)$. Aharoni–Haxell supplies disjoint representatives for the retained payers. This is used for each of the ten disjoint programs.

Their total matched payer count is $(c_2+o(1))x/\log x$ where $c_2=10U/\varphi(505)=7/40000$. As in the single-program estimate, fix $0<d<11c_2/6$, and take the main endpoint margin small enough. The secondary supply exceeds the remaining $(6d/11+O(\tau)+o(1))x/\log x$ singleton demand. The height condition holds throughout since $1.1+11c_2/6<.058\cdot19$. Letting $d$ approach this endpoint proves the stated restricted liminf. The explicit unrestricted two-sided growth required in Erdős 687(i) remains open.
