# The density threshold for covered coordinate faces of bounded algebraic degree

In $Q_n$ let $f_i(x)$ indicate whether the edge in direction $i$ incident to $x$ is retained. It ignores $x_i$. A graph is square-free if no coordinate square has four retained edges, and covered if every coordinate square has a retained edge. Degree in this note means the degree of the multilinear $\mathbb F_2$ polynomial for each directional indicator.

For each fixed $d\ge1$ there is an effectively computable sharp threshold $L_d<1/2$ with the following properties.

* Every sequence of square-free graphs with row degrees at most $d$ and $\liminf p(H_n)>L_d$ has **actual coordinate faces of dimensions tending to infinity on which every square is covered**. Their densities tend to $1/2$. Every square on each of these faces has some direction with exactly one of its two parallel sides retained.
* There are degree-$d$-bounded square-free examples of densities tending to $L_d$ such that **every** growing sequence of their coordinate faces has vacancy bounded away from zero. The outside bits and the moving axes can be chosen after seeing the graph.
* The positive conclusion also holds if the mean directional Hamming distance to degree-at-most-$d$ polynomials tends to zero. Those approximating rows may individually be chosen without requiring joint square-freeness, and the resulting covered faces still belong to the original graph.

An explicit bound and the first seven exact values are
$$
 q=\min\{2^k:2^k>d\},\qquad
 L_d\le\frac12-\frac{2^{\lceil2(q-1)/d\rceil-1}}{q^2},\qquad
 (L_1,\ldots,L_7)=(0,\tfrac14,\tfrac38,\tfrac38,\tfrac7{16},\tfrac7{16},\tfrac{15}{32}).
$$
The bound is exact for every $d=2^k-1$. These are thresholds for extracting growing covered faces in the indicated class. The argument gives a finite Ramsey dimension bound, without an assertion of a proportional-dimensional face. The [quadratic two-bank argument](quadratic_subface_descent.md) gives a linear-dimensional face with vanishing vacancy at half density. The unrestricted Erdős problem remains open.

## Extracting a common table while preserving an edge average

Fix an order on the axes. For a marker $i$ let $P_i,S_i$ count one-bits strictly before and after $i$, respectively, modulo $q$. For any $m$ and $\gamma>0$, every sufficiently large graph with row degrees at most $d$ contains an actual coordinate face of dimension at least $m$ whose rows all have the form
$$
                        g(P_i,S_i)
$$
for **one common table** $g:(\mathbb Z/q)^2\to\{0,1\}$ with uniform table mean $\mu(g)\ge p(H)-\gamma$. This extraction alone does not require square-freeness.

The [residual-degree Ramsey argument](bounded_degree_rows.md) starts with rows $g_i(P_i,S_i)+A_i(x)$, where the addition is modulo two and $\deg A_i\le k$. Initially $g_i=0$ and $k=d$. In a cube of current density $b$, at least a fraction $\beta$ of the axes have row means at least $b-\beta$, for $0<\beta<1$. If $b<\beta$ they all qualify. Otherwise this follows by bounding each remaining mean by $b-\beta$ and each qualifying one by one. From just the qualifying axes, color every ordered $(k+1)$-subset by the $k+1$ top coefficients obtained by marking in turn each axis and taking the monomial on the others. On a homogeneous set, the pure retained-variable degree-$k$ terms in each residual are a sum of $e_a(x_{<i})e_{k-a}(x_{>i})$ with coefficients depending on $a$ only. Here $e_j=\binom{|x|}{j}$ modulo two depends only on $|x|\bmod q$ since $j<q$. Absorb these terms in the tables. Fixing outside variables reduces the remaining residual degree by at least one for every outside assignment. Average over the outside assignments to select one whose density is at least $b-\beta$. The active cube therefore retains its density to within $d\beta$ in total after $d$ stages.

The final rows may still have different tables. An average row's actual mean differs from its uniform table mean, in mean absolute difference, by at most $C_q/N$ on an $N$-cube, where $C_q=(q-1)/(1-\cos(\pi/q))$. The two interval weights are independent. On $t$ independent fair bits the variation distance of their sum modulo $q$ from uniform is at most $(q-1)\cos(\pi/q)^t/2$ by cyclic Fourier inversion, with the trivial bound at $t=0$. Sum these errors over the prefixes and suffixes. For $C_q/N\le\beta$, a fraction at least $\beta$ of rows consequently have table mean at least $b-2\beta$. There are at most $2^{q^2}$ tables. Choose $m$ rows with one qualifying table and set all other active bits to zero. This last zero restriction retains the common table exactly. Choose $\beta\le\gamma/(d+2)$.

For an explicit sufficient starting size let $T_0$ exceed both $C_q/\beta$ and $2^{q^2}m/\beta$. Recursively take $T_k=\lceil R_{k+1}(2^{k+1},T_{k-1})/\beta\rceil$ for $1\le k\le d$, increasing $m$ to at least $3(q-1)+2$ when using the structural conclusions below. The finite multicolor hypergraph Ramsey number $R$ is sufficient even when the selected set and the fixed bits at later stages depend on earlier assignments.

## Which common tables are possible

For $h\in\mathbb Z/q$ let $U_h=\{u:g(u,h-u)=1\}$. On a square with markers $i<j$, the free outside one-count residues before, between, and after the two markers can be set to any $a,b,c$ independently when each interval contains at least $q-1$ coordinates. With $h=a+b+c$, the lower marker's two flags are $g(a,h-a)$ and $g(a,h+1-a)$. The upper marker's are $g(a+b,h-a-b)$ and $g(a+b+1,h-a-b)$. Thus square-freeness holds on all dimensions exactly when, for every $h$, there is $e_h\in\{0,1\}$ with
$$
                         (U_h+e_h)\cap U_{h+1}=\varnothing .
$$
A common table realized in dimension $3(q-1)+2$ or greater already satisfies the same condition. It implies $|U_h|+|U_{h+1}|\le q$ and $\mu(g)\le1/2$. Equality in the mean forces equality at every step and therefore
$$
                      U_{h+1}=(\mathbb Z/q)\setminus(U_h+e_h).
$$
At level $h$, the lower marker when $e_h=0$, or the upper marker when $e_h=1$, has exactly one retained edge among its two parallel sides. This holds on **all** squares, including ones with short intervals. Conversely a covered square-free common table has mean exactly $1/2$ since the complemented table is also square-free. A balanced table produces finite-face edge density $1/2+O_q(1/m)$ by the modular mixing bound above.

In a common table realized by degree-at-most-$d$ rows, take a marker with at least $q-1$ active coordinates on either side. On $q-1$ bits from each side, the symmetric multilinear polynomial is a sum of
$$
          \binom{u}{a}\binom{v}{b}\pmod2,\qquad a+b\le d,\quad 0\le a,b<q.
$$
All monomials with the same pair of cardinalities have the same coefficient by symmetry and uniqueness of the multilinear representation. These residue values exhaust $g$. Conversely every table of this form gives actual row degree at most $d$ on every dimension. The number $L_d$ is exactly the largest $\mu(g)$ among these finite tables that satisfy the square-free transition test and have at least one empty residue triple $(a,b,c)$. The zero table ensures this set is nonempty. The density-preserving extraction gives the upper threshold.

To prove sharpness, use a maximizing table on all axes of increasingly large cubes. Its vacancy converges to its strictly positive vacancy $v_g$ in the uniform three-residue test. In fact **every** growing coordinate restriction has vacancy $v_g+O_q(1/m)$ uniformly over the moving axes and the exterior assignments. For a pair of markers the three gap counts from fixed exterior one-bits add fixed offsets to the active prefix, middle and suffix weights. The complete four-side test is precisely the original table evaluated after these three residue translations. Independent uniform residues are unchanged by all three translations.

More generally every fixed ordered pattern on $r$ marked directions has its original uniform-residue law on every $m$-dimensional restriction, up to $O_{q,r}(1/m)$. The positions of a uniformly selected ordered $r$-set split the remaining $m-r$ axes into a uniformly distributed weak composition with $r+1$ parts. For each gap length $L$, $\Pr(L=\ell)\le r/m$, by counting compositions (the largest probability is at zero). Conditional on the positions, the free wall-to-wall gap counts are independent binomials, shifted by the fixed exterior ones in those gaps. Their joint variation distance from independent uniform residues is at most the sum of the $r+1$ modular mixing errors. Averaging each geometric series proves the asserted rate, also for an entire finite marked pattern law. This sharp law of the lower example requires no favorable choice of exterior bits.

For approximating rows, first choose a slowly growing $m$ and restrict to an $m$-face where the approximants are exact. If the global mean Hamming error is $\eta$, discard axes having error larger than $\sqrt\eta$. Their fraction vanishes. Select $m$ of the rest with average original density at least $p(H)-o(1)$, and choose the outside assignment uniformly. The expected number of erroneous edges in the face is at most $m2^{m-1}\sqrt\eta$. Choose $m\to\infty$ sufficiently slowly to make this vanish. With probability tending to one the entire face is error-free. On some error-free face the density is at least $p(H)-o(1)$ by boundedness and the unconditional average. On it the exact theorem applies. Thus the eventual growing covered faces are exact even under vanishing approximation error.

## Arithmetic of the gap

Write $u,v$ in binary. Modulo two, $\binom{u}{a}$ is the product of the bits indicated by $a$, from the coefficients of $\prod_{j:u_j=1}(1+T^{2^j})$. Give the two copies of bit $j$ weight $2^j$. Each monomial in $g$ has weighted degree at most $d$. Their total available weight is $2(q-1)$.

Every table's number of ones is divisible by $2^{\lceil2(q-1)/d\rceil-1}$. To see this, expand the Boolean XOR of its monomials as an integer sum. A product of $j\ge1$ chosen monomials has coefficient $(-2)^{j-1}$. If their variables omit $s$ of the $2\log_2q$ bits, its sum over all inputs contributes a multiple of $2^{j-1+s}$. The union has weight at most $jd$, and each omitted variable weighs at most $d$, so $j+s\ge\lceil2(q-1)/d\rceil$. This also handles a constant monomial. The count $q^2/2$ obeys the divisibility because the suffix-parity table is admissible and balanced. A strictly smaller count loses at least this divisor.

For $d=q-1$, take $b(u)$ to indicate the even residues other than zero and set $g(u,v)=b(u)\mathbin{\mathrm{xor}}b(u+v)$. Both univariate count functions have degree at most $q-1$ on the original bits, since all binomial basis functions on the residues have that degree bound. At total level $h$ the occupied set is the support of $b$ or its complement according to $b(h)$. Adjacent levels with different $b(h)$ use $e_h=0$. When both values are zero, use $e_h=1$ since the support contains no consecutive residues; two adjacent ones are impossible. The uniform mean is $2(1/2-1/q)(1/2+1/q)=1/2-2/q^2$, as $u$ and $u+v$ are independent uniform residues. It has a vacancy because its complement has mean exceeding $1/2$ and cannot pass the square-free test. This attains the bound including $q=2$.

The companion replay directly enumerates residue triples for all tables through degree four. An independent transition-set enumeration agrees on those totals and checks all 2,097,152 degree-five tables. Explicit lower-bound tables and the proved divisibility establish degrees six and seven as well. The replay independently decodes their weighted degrees and checks all common exterior phase shifts. No Lean verification is asserted for this theorem.

## Two additional sharp degree ranges

For $q\ge8$ and $q/2\le d<2(q-1)/3$, the arithmetic bound is attained by the preceding construction of period $q/2$ and degree $q/2-1$. Both its density gap and the upper-bound gap are $8/q^2$.

For every $q\ge8$ the bound is also exact at $d=q-3$ and $q-2$, where the density gap is $4/q^2$. Put $m=q/2$, let $b_Q$ indicate the even nonzero residues modulo $Q$, and write
$$
 A(h)=2\lfloor h/4\rfloor+{\bf1}_{\,h\bmod4\ne0}\pmod m,\qquad
 g(u,v)=b_m(u-A(h))\mathbin{\rm xor}b_q(h),\quad h=u+v\bmod q .
$$
The cyclic increments of $A$ are zero or one. If $b_q(h)$ changes, take $e_h=A(h+1)-A(h)$ so that the two sets are complements after this shift. If both values are zero, take the other shift, so that two subsets of even residues are shifted by an odd difference and cannot intersect. Consecutive positive values of $b_q$ are impossible. The square-free test therefore holds. Conditional on $h$, $u-A(h)$ is uniform modulo $m$. The two Boolean operands are independent with biases $1/2-1/m$ and $1/2-1/q$, giving $\mu(g)=1/2-4/q^2$.

To check the degree bound, work in the two binary words for $u,h$ with bit weights $2^j$. Substituting $h=u+v$ preserves the weighted-degree upper bound since each weight-$2^j$ bit of a sum is $\binom{u+v}{2^j}$ modulo two, and the finite binomial addition formula has total weight $2^j$. The low bit of $A$ is $h_0\lor h_1$ and $A_j=h_{j+1}$ for $1\le j\le\log_2q-2$. Up to terms of weighted degree at most three, $g$ is the sum of the two indicators $u\bmod m=A(h)$ and $h=0$. Put
$$
 E=\prod_{j=1}^{\log_2q-2}(1+u_j+h_{j+1}),\qquad E_0=E|_{u=0}.
$$
The sum of the indicators is $u_0 E+(1+h_0)(1+h_1)(E+E_0)$. Here $\deg E\le q-4$, and every term in $E+E_0$ takes at least one $u_j$ in place of a possible $h_{j+1}$, saving at least two units of weighted degree. Thus both terms have degree at most $q-3$. The direct replay checks the four periods from 8 to 64, including their actual multilinear degrees.

The finite extraction bound permits a slowly increasing algebraic degree. Write $\log_2^* n$ for the number of iterated base-two logarithms required to reach at most one. If
$
 \limsup_{n\to\infty}\frac{d_n}{\sqrt{\log_2^* n}}<1,\qquad
 q_n=\min\{2^k:2^k>d_n\},\qquad
 p(H_n)\ge\tfrac12-1/q_n^2 ,
$
then there are covered coordinate faces of growing dimension and density tending to one half. Here the strict ratio bound is sufficient and no optimal growth rate is claimed.

For an explicit estimate choose $\beta=1/[2(d+2)q^2]$ and choose the desired face size $m$ at least $(\log_2^* n+2)^3$. The total density loss is at most $1/(2q^2)$, smaller than the gap to a vacant table, which is at least $2/q^2$. The mixing error $C_q/m$ on the extracted cube tends to zero. It suffices to check the growth of $T_d$. For $R=R_{t-1}(c,N)$, the usual successive-point proof fixes the colors of every new $(t-1)$-tuple toward a future reservoir. At most $\binom{R+1}{t-1}$ refinements are made before $R$ stabilized points and a final point are selected. Thus $(R+2)c^{(R+2)^{t-1}}$ input points suffice. For $c\le2^{d+1},t\le d+1$ and $R\ge2^{2(d+1)+4}$ this is at most $2^{2^R}$, since $(t-1)\log_2(R+2)+\log_2\log_2 c+2\le R$. Enlarge $T_0$ to this lower bound. The base $R_1(c,N)\le cN$ adds at most one iterated logarithm and multiplication by $1/\beta$, with rounding, adds at most one more in each outer stage. Therefore
$
       \log_2^* T_d\le \log_2^*T_0+d(d+1)+2d .
$
With $m=\lceil(\log_2^*n+2)^3\rceil$ (enlarged by $3q$ if necessary), $\log_2^*T_0=o(\log_2^*n)$. The strict ratio assumption makes $T_d\le n$ for all sufficiently large $n$. The argument also applies when $d_n$ is bounded.

## A finite optimization principle for edge colors

The common-table extraction also gives an exact limiting optimization for a fixed finite family of forbidden colored coordinate-face patterns. Suppose an edge color is encoded in a fixed number $c$ of bits, each direction's $c$ indicator bits have algebraic degree at most $d$, and each color earns a fixed reward in $[0,1]$. In the Ramsey step color the top coefficients of all $c$ bits together, using at most $2^{c(k+1)}$ colors at level $k$. Select high *reward* axes before each step and preserve their average over the random outside bits. At the last level there are at most $2^{cq^2}$ possible row tables. A common table with expected reward at least the original average minus an arbitrary tolerance follows just as above. Only the bounded reward range and its definition on a single edge enter this density step.

Conversely any admissible common table produces a sequence attaining its uniform residue reward. For a forbidden $t$-dimensional face, the cube model on a chosen $t$-set of axes depends on the $(t+1)$ exterior gap weights modulo $q$. Every such residue tuple is already realizable in dimension $t+(t+1)(q-1)$. Consequently admissibility for the whole list is an exact finite predicate, together with the weighted-degree test for each output bit. The maximum limiting edge reward over the class is exactly the largest uniform reward of a common table passing those tests, provided the class has graphs in arbitrarily large dimensions. The statement optimizes a reward on individual edges; the two-axis vacancy frequency of a general input need not survive the extraction.
