# A continuous conditional law for exact signed witnesses

Let $\mu$ be any normalized tangent of integer $B_3$ sets of size $n\to\infty$ in intervals of length at most $Dn^3$, as in [SeparatedFiveWitnessTangents.md](SeparatedFiveWitnessTangents.md). Write $T(u)=u_1+u_2+u_3-u_4-u_5$. If $F$ is the continuous density of $T_*\mu^5$, then on the whole open set $\{F>0\}$ there is a unique weakly continuous probability kernel $\pi_x$ with the disintegration identity
\[
              \int \psi(u)\,d\mu^5(u)
             =\int F(x)\int\psi(u)\,d\pi_x(u)\,dx ,
             \qquad T(u)=x\quad\pi_x\text{-a.s.}
\]
Here $\mu^k$ denotes product measure. For each specified target $x$ with $F(x)>0$, every two-coordinate marginal is bounded by $(6D/F(x))\mu^2$ and every three-coordinate marginal has a density in $L^2(\mu^3)$ with norm at most $\sqrt{24}\,D/F(x)$. These are pointwise-in-$x$ statements, including at targets in the singular support of $\mu$.

For every $x$ in a fixed neighborhood of $\operatorname{supp}\mu$, there is a Cantor family of exact representations of $x$ with pairwise disjoint five-point supporting sets. Each has all six entries separated by a uniform positive distance. The family may be required to avoid an arbitrary Borel forbidden set of sufficiently small $\mu$-mass. The constants are uniform over the targets in this neighborhood.

## Signed three-coordinate densities

Every signed three-variable pushforward of $\mu^3$ has a density bounded by $6D$. For like signs, each integer has at most six ordered old triple representations at the discrete level. In the case of two positive and one negative summand, discard the $O(n^2)$ triples in which the negative input coincides with a positive input; their normalized total mass is $O(1/n)$. Every remaining signed integer has at most two ordered presentations by proper $2-1$ uniqueness. Multiplying these per-site bounds by the number of lattice sites in a rescaled interval and passing to the weak limit proves the bound, including reflected sign patterns. For any signed pair its density has $L^2$ norm at most $2\sqrt D$ by the signed pair shift bound in the companion note.

## Constructing the exact kernel

For any continuous $\psi$ on $K^5$, where $K=\operatorname{supp}\mu$, the measure $T_*(\psi\mu^5)$ has a continuous density $F_\psi$. First take $\psi(u)=\prod_i g_i(u_i)$ with continuous bounded $g_i$. Group the signed inputs into two pairs and a singleton. Each weighted pair density is dominated in absolute value by the unweighted signed pair density times the suprema of the relevant weights. Thus both lie in $L^2$ and their convolution is bounded and continuous. Convolution with the remaining finite signed measure preserves continuity. Linear combinations of products uniformly approximate every continuous $\psi$ on the compact product. The density differences satisfy
\[
                   |F_{\psi_1}(x)-F_{\psi_2}(x)|
                 \le \|\psi_1-\psi_2\|_\infty F(x)
\]
first almost everywhere by domination, then everywhere by continuity. This gives the continuous limit $F_\psi$. For $F(x)>0$, the positive norm-one functional $\psi\mapsto F_\psi(x)/F(x)$ defines $\pi_x$ by the Riesz representation theorem. Continuity in $x$ follows for every test function, and approximating output test functions shows $T=x$ on its support. For example $F_{\psi g(T)}(x)=g(x)F_\psi(x)$ for continuous $g$. The integration identity and uniqueness of the weakly continuous version follow immediately.

For a set $S$ of two or three coordinate indices let $T_S$ be the corresponding signed subtotal, and let $f_{S^c}$ be a density of the complementary subtotal. The marginal density at fixed $x$ is
\[
             \frac{ f_{S^c}(x-T_S(u_S))}{F(x)}
                   \quad\text{relative to }\mu^{|S|}.
\]
For two coordinates, smooth the complementary three-variable density and pass to the limit in $L^1(\mu^2)$: the complementary density is bounded and compactly supported, hence in $L^2$, and the two-coordinate subtotal has an $L^2$ density. The error is bounded uniformly in $x$ by the product of the two $L^2$ norms (with the approximation error in the first factor). For three coordinates, smooth the complementary pair density in $L^2$; its composition with $x-T_S$ converges in $L^2(\mu^3)$ uniformly in $x$, since the signed three-variable subtotal density is bounded by $6D$. Thus for each $x$, arbitrary versions agree $\mu^{|S|}$-almost everywhere, the displayed formula gives the continuous disintegration, and the asserted bounds follow. In particular each one-coordinate marginal is also bounded by $(6D/F(x))\mu$.

## Capacity for separated representatives

On a compact neighborhood of $K$ the lower bound $F(x)\ge b>0$ holds by the companion note. The marginal bounds give a direct union estimate. The conditional probability that two indicated variables are within $\delta$ is at most $(6D/b)(\mu^2)\{|u-v|\le\delta\}$. The conditional probability that an indicated variable is within $\delta$ of the target is at most $(6D/b)\sup_t\mu([t-\delta,t+\delta])$. Both tend to zero uniformly in $x$. Any forbidden set of $\mu$-mass $\alpha$ costs at most $30D\alpha/b$ in conditional probability, by the five one-coordinate bounds. Choose a fixed separation and forbidden-mass threshold such that a positive proportion of the conditional measure survives all these exclusions. By regularity the forbidden set may first be enclosed in a slightly larger open set of sufficiently small mass. Remaining tuples in the closed complement are separated from one another within each tuple, including from the target. The restricted conditional probability still has nonatomic coordinate marginals.

Here is an explicit Cantor construction in its compact support. At each level take two tuples in the interior, relative to this support, of each previously chosen neighborhood, always avoiding all coordinates of the finitely many tuples already chosen at this level. Such choices are available because the neighborhoods have positive measure and all coordinate marginals are nonatomic. Select small closed product neighborhoods around the new tuples, nested inside their parent neighborhoods and with nonempty relative interiors. Across different children all coordinate neighborhoods are disjoint, since all coordinates of the finitely many chosen tuples are distinct. Make their diameters tend to zero by level. Each binary branch determines an exact tuple in the compact support; two distinct branches split into children with disjoint coordinate sets. This gives continuum many pairwise disjoint representations, all subject to the same fixed physical separation and forbidden set.

These laws describe exact equalities in the rescaled real limit. The integer sites supporting disjoint witnesses at large finite scales are quantified separately in the companion note.
