# A diameter thirteen-cycle with at most eight distances is regular

Suppose thirteen planar sites have diameter graph equal to a thirteen-cycle. If they determine at most eight positive distances, they form a regular thirteen-gon. Thus a nonregular such cycle forces at least nine positive distances on its vertices alone. The assertion applies to the core of a larger diameter graph with leaves. The verification below uses exact rational polynomial arithmetic and finite cyclic words.

## Distances of steps one, two and five

Normalize the diameter to one. The [odd-cycle geometry](../../odd_diameter_rigidity/proof.md) gives a strictly convex hull on these sites, step-six chords for its diameter cycle, and strictly increasing chord lengths along either boundary direction up through step six from each vertex. In particular a step-$t$ chord can have rank no smaller than $t$ and no larger than $t+2$. Here a shorter overall palette can only improve the upper bound. Follow the star of unit diameters by boundary advance six. At each star turn the exterior angle is $\pi-a_i$, with $\sum_{i=0}^{12}a_i=\pi$. Two successive unit edges span a boundary side of length $A(a_i)=2\sin(a_i/2)$. Thus $0<a_i<\pi/3$, since a boundary side is strictly less than the diameter. At most three different angles occur since boundary sides have ranks at most three. If the angle is constant the unit-edge polygon is a rotation orbit and the cycle is regular.

Four consecutive unit edges give a step-two chord, because $4\cdot6\equiv-2\bmod13$. Its squared length at three successive apex angles is
\[
  F(a,b,c)=A(a)^2+A(c)^2+2A(a)A(c)\cos(b+(a+c)/2).
\]
This follows by adding the unit vectors with consecutive directional multipliers $-e^{-ia},-e^{-ib},-e^{-ic}$. Reversal exchanges $a,c$ without changing $F$. Further, $F$ is strictly decreasing in $b$ and strictly increasing in each of $a,c$ over the full open cube $(0,\pi/3)^3$. For the middle derivative the sine of $b+(a+c)/2$ is positive. For the first derivative, direct differentiation gives
\[
  \tfrac12\partial_a F=\sin a+A(c)\cos(a+b+c/2)
  =[1-A(c)\sin(b+c/2)]\sin a+A(c)\cos(b+c/2)\cos a>0,
\]
since $A(c)<1$ and $b+c/2<\pi/2$. The step-two chord strictly exceeds each of the two adjacent boundary sides represented by its outer angles.

The displacement across three consecutive unit edges gives a step-five chord since $3\cdot6\equiv5\bmod13$. Its square is
\[
  G(a,b)=3-2\cos a-2\cos b+2\cos(a+b).
\]
It decreases strictly in each angle in the same open cube, for example $\partial_a G=-4\sin(b/2)\cos(a+b/2)<0$. There are only three available ranks for this step, namely 5, 6 and 7; the diameter occupies step six and has strictly greater rank.

## Two different apex angles

Label the less frequent symbol 1 without loss, with count $q$ in $\{1,\ldots,6\}$, and let $p=13-q$. Put $X=e^{-ia}$, $Y=e^{-ib}$ for the two angles. Then $X^pY^q=-1$, and $\gcd(p,q)=1$. Choose signs $\epsilon,\delta$ with $\epsilon^p\delta^q=-1$. The parameterization
\[
                         X=\epsilon t^q,\qquad Y=\delta t^{-p}
\]
covers the entire physical locus with $|t|=1$. Indeed for $X'=X/\epsilon,Y'=Y/\delta$ and integers $u,v$ with $uq-vp=1$, take $t=(X')^u(Y')^v$ and use $(X')^p(Y')^q=1$.

Up to rotation and reversal there are 189 binary words. The [binary verifier](c13_binary_words.py) generates every one. Starting from the first unit edge $1$, it successively multiplies directions by $-X$ or $-Y$. Their sum is an integer Laurent polynomial $K(t)$ which must vanish. Since $|t|=1$, the reciprocal Laurent polynomial also vanishes. The program clears monomial factors, takes the squarefree gcd and factors over $\mathbb Q$. The irreducible polynomial of each possible $t$ divides this gcd. In that quotient field equality of any coordinates or squared lengths is decided by polynomial remainders, using inverse powers to conjugate the physical unit parameter.

Across the factors it finds 189 equal-angle branches, 62 with coincident vertices, 48 with a symbol equal to $1$ or $-1$ and hence inadmissible apex angle, and ten with at least nine distinct squared lengths. These are counts of word-factor pairs. Each nonconstant equal-angle realization belongs to the regular case already handled; neither flat angles nor coincident sites meet the hypotheses. [Exact output](c13_binary_words.txt)

## Three different apex angles

Here the increasing angles $\alpha<\beta<\gamma$ correspond to the first three global lengths. Encode them as 0, 1, 2 in the cyclic star word. For each length-three factor store the sorted outer indices and the middle index as $(i,j,k)$ with $i\le k$. The rank of its step-two chord is between $2+k$ and 4, because it exceeds the boundary side encoded by $k$. Its rank strictly increases under increasing the two outer indices and decreasing the middle one, when at least one changes. For adjacent unordered pairs, coordinatewise increasing indices strictly decrease their step-five chords, so a chain of four distinct such ordered comparisons is impossible.

The [word verifier](c13_ternary_words.cpp) checks all $3^{13}$ words, retains usage of all three labels, and identifies only cyclic rotations and reversal. It examines all 61,278 resulting words against the two order restrictions. The triple ranks are propagated from lower estimates in increasing topological weight $i+k-j$, and adjacent-pair chains are propagated on the sorted unordered pairs. Exactly [52 cyclic words](c13_ternary_words.txt) remain. The C++ program can be compiled with a C++17 compiler; its output supplies the input to the next program.

For each retained word, the [angle verifier](c13_ternary_angles.py) tries every assignment of ranks in $2+k,\ldots,4$ to its different triple types and imposes the strict comparisons. A rank of 2 or 3 means the squared chord equals the side square for $\beta$ or $\gamma$ respectively. All triples receiving rank 4 must agree with one representative, which always exists since some triple has $\gamma$ as outer letter. The 88 assignments yield 33 distinct local systems, each accompanied by all its possible angle-count triples $(p,q,r)$.

Here are the rational equations and their full feasibility test. Let $x=\tan(\alpha/2)$, $y=\tan(\beta/2)$ and $z=\tan(\gamma/2)$. They satisfy $0<x<y<z<1/\sqrt3<3/5$ and $x<1/8$, the latter since $\alpha<\pi/13$ and $\tan(\pi/26)<1/8$. For instance use $\tan t\le t/(1-t^2/2)$ and $\pi<22/7$. If $s,t,u$ are the half-angle tangents of an ordered angle triple, then
\[
 F/4=\frac{(s+u-2stu)^2+t^2(u-s)^2}{(1+s^2)(1+t^2)(1+u^2)},\qquad A^2/4=\frac{s^2}{1+s^2}.
\]
The first identity can also be obtained by writing $e^{ia}=(1+is)/(1-is)$ in the four-edge displacement. All denominators are positive. If an additional relation from the angle counts is needed, $\sum a_i=\pi$ implies
\[
       \operatorname{Re}\big((1+ix)^p(1+iy)^q(1+iz)^r\big)=0.
\]

The verifier factors over $\mathbb Q$ the numerator of each required equality. With several possible factors, any one may vanish. A factor with coefficients of just one sign cannot vanish on positive inputs. The same test after the substitution $v_i=3(t_1+\cdots+t_i)/(5(1+\sum t_j))$, with $t_j>0$, tests the full domain $0<v_1<\cdots<v_k<3/5$ for either $k=3$ or $k=2$ surviving ordered variables. The cleared denominator is positive.

In each system some necessary disjunction has only factors linear in a variable after that sign screening. The program visits every admissible factor of the chosen disjunction. For a linear equation $dv+c=0$ it certifies that either $d$ or $c$ is nonzero throughout the domain by the same sign test. Hence $d\ne0$ at any feasible solution and it substitutes $v=-c/d$ into all other requirements. It clears denominators and removes factors explicitly forbidden by the original strict inequalities or by $d\ne0$. A disjunction with an identically vanishing alternative imposes no condition. Additional sign tests retain a finite collection of bivariate factor alternatives.

If a necessary first factor is $f(a,b)$, every other necessary disjunction with eligible factors $g$ forces the retained variable $a$ to be a zero of the product of $\operatorname{Res}_b(f,g)$, unless $f$ already occurs in that disjunction. Taking the gcd of these products never loses an admissible root. The rational Sturm test removes $a=0$, $3a^2=1$, and when $a=x$ also $8a=1$, all strictly outside the allowed domain. It may then use the wider closed interval $[0,3/5]$ or $[0,1/8]$ respectively. Where the projected gcd still permits a root, the program adds the resultant of $f$ with the angle-count relation under the same rational substitution, separately for all realizable count triples. There are 33 linear branches, 34 projected factors and twelve count-specific final tests. No physical branch remains. [Exact output](c13_ternary_angles.txt)

## Consequence for the first open cardinality

At eighteen sites and eight distances the thirteen-cycle is impossible, because a regular thirteen-gon contradicts the independently checked [populated-circle obstruction](../concurrent_review/populated_circle.md), with $39>4\cdot8+2$ and the all-circle or circle-plus-center exception already excluded. Together with the [endpoint bound of thirteen](fourteen_all_edges.md), every hypothetical eighteen-site counterexample therefore admits a vertex cover of its diameter edges of size at most six. A forest is bipartite, so minimum vertex cover equals maximum matching and is at most $\lfloor13/2\rfloor=6$. For an odd cycle with attached leaves the same cover/matching equality follows by choosing the leaf parents and then minimum covers of the remaining paths, as in the [cover formula](../../diameter_induction/endpoint_chains.md). A bare cycle remaining after excluding the thirteen-cycle has at most eleven vertices and hence minimum cover at most six. These cases cover the nonisolated diameter graph. Removing this cover leaves at least twelve sites with at most seven distances. Such a core is a necessary condition; this does not exclude every such core or settle eighteen sites.
