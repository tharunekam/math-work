# A circle sample and one external site

**Theorem.** Let a planar set contain $k$ sites on a circle and a site $x$ that lies neither on that circle nor at its center. If the whole set determines at most $d$ distinct positive distances and $d\ge6$, then
\[
 3k\le4d+2.
\]
If the $k$ sampled sites include an antipodal pair, then $3k\le4d$. No general-position assumption is required.

**Counterexample consequence.** A set of $n=2d+2$ sites with no three collinear and $d\ge6$ distances has at most $\lfloor(2n-2)/3\rfloor$ sites on any circle and at most $\lfloor(2n-4)/3\rfloor$ on any circle whose sampled sites include an antipodal pair. In particular, any collection of diameter segments with a common midpoint has at most $\lfloor 2d/3\rfloor$ members. Such segments automatically have antipodal endpoints on their common circle. Other diameter segments or edges at those endpoints need no restrictions.

## An inverse statement for the sampled circle

Scale the radius to one and identify its angular group with $\mathbb R/2\pi\mathbb Z$. Denote the set of sampled angles by $A$, and put $D=A-A$, $b=|D|$. Each nonzero angular difference determines its squared chord length, and two differences determine the same length exactly when they differ by sign. As $0\in D$, this gives $b\le 2d+1$ always and $b\le 2d$ when $\pi\in D$. Let $u=2d+1$ in the first case, or $u=2d$ when invoking the antipodal refinement. Suppose $3k>2u$.

For any $v=a-b$ with $a,b$ in $A$, the translates $A-a$ and $A-b$ both lie in $D$. Their intersection has at least $2k-|D|$ elements. Translating back shows that more than half the sites $z$ of $A$ satisfy $z+v$ in $A$, since $2k-|D|>k/2$. For $v,w$ in $D$, more than half of $A$ permit the shift $+v$ and more than half permit the shift $-w$. At some common site $z$ we therefore have $z+v,z-w$ in $A$. Hence $v+w$ lies in $D$. As $D$ is symmetric and contains zero, it is a finite subgroup, of order $q=|D|$. The set $A$ lies in a translate of this subgroup, and the corresponding grid is a regular $q$-gon. Every possible chord length of the grid occurs for the sample since $D$ is the full difference subgroup. In particular $k\le q\le u$. The antipodal case has even $q$. The old positive squared palette $C$ has size $\lfloor q/2\rfloor$.

Write $r>0$ for the radius of $x$ after normalization, so $r\ne1$. Each squared spoke from $x$ to the sample occurs at most twice. There are at least $\lceil k/2\rceil$ distinct spokes. Since $k>2u/3\ge4d/3>d$, two spokes coincide. The line from the center to $x$ is the perpendicular bisector of the corresponding chord, a line at angle $\pi a/q$ relative to a fixed grid vertex, for an integer $a$. Changing the reference vertex by one angular step changes $a$ by two. Its parity is sufficient to recover the set of all possible signed cosine projections of the grid onto that ray.

Let $I$ be the number of positive squared lengths shared by the actual spokes and $C$. Counting their union gives
\[
 I\ge\lfloor q/2\rfloor+\lceil k/2\rceil-d\ge k-d>d/3.
\]

## All large orders

A shared length gives the equality
\[
   1+r^2-r(X+X^{-1})=2-(Y+Y^{-1})
\]
at roots of unity $X,Y$, where $X$ measures angular difference from the ray to $x$ and $Y$ is an old grid difference. The Laurent polynomial has Newton polygon the area-two diamond. It cannot vanish on a one-dimensional torus coset $X=\alpha z^s$, $Y=\beta z^t$ with integers $s,t$ not both zero and $\alpha,\beta\ne0$. If both $s,t$ are nonzero, its constant coefficient $r^2-1$ is unmatched. If precisely one is nonzero, the two extreme powers contributed by that variable are unmatched. Beukers and Smyth's theorem and its infinite-case characterization give at most $22\cdot2=44$ torsion points. [Beukers and Smyth, Section 4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

Each old length is represented by two inverses $Y,Y^{-1}$ except the possible diameter. The spokes similarly supply two inverses $X,X^{-1}$ in the ambient root-of-unity group, except for at most two axis-end lengths. An endpoint incidence can reduce the usual four pairs for its length by at most two. Therefore there are at least $4I-6$ torsion pairs and $I\le12$. This contradicts $I>d/3$ as soon as $d\ge36$.

## The finite orders

For $6\le d\le35$, we have $q\le71$. The companion script uses the complete grid to upper-bound $I$ for both axis parities. Here is the argument justifying a split-prime certificate, including all exceptional residues.

Set $\zeta=\exp(\pi i/q)$, of exact order $m=2q$. Define $\tau_j=\zeta^j+\zeta^{-j}$, with indices modulo $m$. For a fixed axis parity $a\bmod2$, the possible real projections are $\{\tau_j:j\equiv a\bmod 2\}$, including any endpoints. The positive old chords have squared values $c_\ell=2-\tau_{2\ell}$, $1\le\ell\le\lfloor q/2\rfloor$. Each real match is a pair $(j,\ell)$ with
\[
   1+r^2-r\tau_j=c_\ell .
\]
In this range $I>d/3\ge2$, so choose two different matched lengths. Their chord values $c_1,c_2$ and their projections $t_1,t_2$ are respectively distinct. Subtraction puts $r=(c_2-c_1)/(t_1-t_2)$ in the fraction field of $\mathbb Z[\zeta]$.

For each $q$ the script verifies a prime $p\equiv1\bmod m$ by trial division and constructs $w\in\mathbb F_p^\times$ of exact order $m$, testing its proper divisors. Thus $\zeta\mapsto w$ gives a ring map $\mathbb Z[\zeta]\to\mathbb F_p$, since $w$ is a root of $\Phi_m$ as seen by factoring $Z^m-1$ and using $p\nmid m$. The trace-injectivity fact is
\[
 (s+s^{-1})-(t+t^{-1})=(s-t)(1-(st)^{-1}).
\]
Hence equality of two power traces over $\mathbb F_p$ is precisely congruence of their exponent labels up to sign modulo $m$, the same as over $\mathbb C$. Distinct projections and distinct chords stay distinct. The map therefore extends to the localization at $t_1-t_2$, and the reduced $r$ is nonzero by its displayed numerator. In particular, this reduction requires no assumption that $r$ is an algebraic integer.

If the residue of $r$ were $\sigma\in\{1,-1\}$, each match would satisfy $\sigma\bar t_j=\overline{\tau_{2\ell}}$ over $\mathbb F_p$. A negative sign can be absorbed by adding $q$ to a trace index, since $w^q=\zeta^q=-1$ in the respective fields. Trace injectivity shows the same signed-trace equality holds over $\mathbb C$. Thus the two selected real pairs would satisfy the match equations both at $r$ and at $\sigma$. Subtraction for these two pairs uniquely determines the radius since their projections differ. This gives $r=\sigma$, impossible. Every real set of $I$ matches injects into the matches for one finite-field radius outside $\{0,1,-1\}$.

For each trace $t$ and each old chord value $c$, the script enumerates the roots of $r^2-tr+(1-c)=0$ by computing all square roots of its discriminant modulo $p$. It increments the count for each permitted radius once. For a nonzero radius, distinct matches have distinct chord values because the projections are distinct and $c=1+r^2-tr$ is injective in $t$. The maximum count over all radii of either parity is a rigorous upper bound for $I$. The code tests every integer triple with
\[
   6\le d\le35,\quad 2u/3<k\le q\le u
\]
and enforces even $q$ in the antipodal refinement. All 3,795 general triples and 1,935 antipodal triples have upper bound strictly smaller than $\lfloor q/2\rfloor+\lceil k/2\rceil-d$. The smallest difference is one in both branches. The script and its complete output are [circle_grid_bound.py](circle_grid_bound.py) and [circle_grid_bound.json](circle_grid_bound.json). This proves the theorem.

## When the circle contains every site apart from its center

For the counterexample consequence, a circle containing every site already gives $\lceil(n-1)/2\rceil=d+1$ distinct lengths from any of its sites. If the sole remaining site is its center, the $2d+1$ circle sites have an angular difference set containing a translate of those $2d+1$ angles and of size at most $2d+1$. Equality forces the angle set to be a complete regular $(2d+1)$-gon: all its translates by the negatives of its members equal its difference set, which after translating the origin is closed under subtraction. The radius is not an old polygon chord because that would require an angular difference of order six in a group of odd order. This gives an additional length beyond the $d$ chords. Consequently the specified off-circle noncentral site exists for every circle in a putative counterexample, and the theorem gives the two asserted bounds.

This is a restricted theorem about populated circles. It leaves configurations with fewer sites on every circle unresolved.
