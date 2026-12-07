# Mixed neighborhoods, edge density, and majority color

Let a two-coloring of the complete graph on $N$ vertices have red and blue degrees $r_v,b_v$, set $m=N-1$, and write $M_{uv}=|N_R(u)\cap N_B(v)|$. Let $D$ bound every $M_{uv}$.

## Three finite identities

The ordered intersections satisfy $M_{uv}-M_{vu}=r_u-r_v$. Both intersections equal the degree of their first red pole less the number of common red neighbors and the indicator of a red edge between the poles. At $u=v$ both sides vanish.

At any vertex $v$, partition the edges from its red neighborhood to its blue neighborhood by their color. A red edge $xy$, with $x\in N_R(v)$ and $y\in N_B(v)$, is counted in $M_{xv}$. A blue one is counted in $M_{vy}$. This gives
$$
r_v b_v=\sum_{x\in N_R(v)}M_{xv}+\sum_{y\in N_B(v)}M_{vy}\le mD.
$$

The unweighted global double count is $\sum_{uv}M_{uv}=\sum_v r_v b_v$. A weighted double count gives
$$
(\sum_u r_u)(\sum_v b_v)=\sum_{u,v}(1+r_u+b_v)M_{uv}.
$$
To verify it, replace the weight by $N+r_u-r_v$. Pair reversal turns the degree-difference term into $\sum_u r_u\sum_v(r_u-r_v)=N\sum_u r_u^2-(\sum_u r_u)^2$. The sum becomes $Nm\sum_u r_u-(\sum_u r_u)^2$, as claimed. The diagonal terms vanish. The weights of the off-diagonal ordered pairs sum to $N^2m$. At red edge density $p$, the identity implies $D\ge p(1-p)m$.

Wigderson's vertex-deletion argument uses the same mixed-intersection statistic. Lemma 4.1, attributed there to Nina Kamčev and Alp Müyesser, gives $D\ge\varepsilon m/4$ when each edge color has density at least $\varepsilon$. This note derives a bound at the exact edge density. It makes no priority claim. See [Wigderson, *Ramsey numbers upon vertex deletion*](https://doi.org/10.1002/jgt.23093), §4.

## Uniform majority above four times the intersection cap

Suppose $m>4D$. The anchored edge count rules out a vertex with tied red and blue degrees. If both majority colors occur, interchange the colors to make the red-majority set $H$ the more numerous class. Fix a vertex $v$ with blue majority and $r=r_v<m/2$. At least $|H|-r\ge m/2-r$ vertices of $H$ are blue neighbors of $v$. For each such $i$, reversal gives $M_{vi}\le D-(r_i-r)\le D-(m/2-r)$. In the anchored cut count at $v$, all the other summands are at most $D$. Thus $m D-r(m-r)\ge(m/2-r)^2$, which simplifies to $mD\ge m^2/4$, a contradiction. Every vertex has the same strict majority color. The red five-cycle and its complement attain $m=4D$ with tied degrees.

## Application to diagonal Ramsey avoiders

In a coloring avoiding monochromatic cliques of size $k+1$, each mixed intersection avoids monochromatic cliques of size $k$. Hence one may take $D=R(k,k)-1$. If the red and blue degrees each satisfy $r_v,b_v\le qD$, positivity of $(qD-r_v)(qD-b_v)$ and $r_vb_v\le mD$ give $(q-1)m\le q^2D$ for $D>0$. Apply this to a critical graph on $R(k+1,k+1)-1$ vertices to obtain $(q-1)R(k+1,k+1)\le q^2 R(k,k)$ for $q\ge2$.

The three arithmetic steps in `RamseyOverlapArithmetic.lean` have an exit-zero kernel receipt. The finite maximum-clique graph and power estimates also have separate receipts. The complete graph-to-ratio applications with $q=34$ for $k\ge256$ and $q=24$ for $k\ge262144$ await their own full native gates. The weighted identity and unanimous-majority argument above have mathematical proofs and exhaustive finite evidence. Their full graph-level Lean declarations remain in development.

## Reproducible finite census

Run `node overlap-census.js 7`. The deterministic enumeration covers all 2,131,018 labeled graphs on orders two through seven and all 14,882,076 anchored vertex counts. It checks every displayed identity and inequality independently, including the stronger weighted edge-pair identity, the degree-variation slack and the strict-majority conclusion. All twelve nonconstant edge-density equality cases up to order seven are labeled five-cycles. The census supplies finite examples and an independent check of the formulas. The general arguments appear above.
