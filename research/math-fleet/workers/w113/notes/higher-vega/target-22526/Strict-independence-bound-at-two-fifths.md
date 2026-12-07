# A quantitative strict large-independence bound on the three remaining 22526 price cones

Consider the original twelve physical sites $(1,2,3,4,5,6,7,8,9,10,12,14)$, with normalized nonnegative capacities $w_v$. Let $I=\{3,4,5,8,10\}$ be a maximum-weight independent set, write $a=w(I)$, $h=1/2-a$, $b=w_4$, and set
$$
t=\min(h,w_2,w_6,w_{12},w_{14}).
$$
For $3/8\le a<1/2$, the minimum unordered half energy satisfies
$$
\boxed{\displaystyle m(w)\le \frac{ah}{2}-\frac{3b^2t^2}{16a^2}.}
$$
All three previously open physical price flags have this same maximum independent set, whose local mask is 668. This inequality requires no minimum-degree condition. Seven coordinates may vanish without forcing its improvement to zero. The argument refines the large-independent-set construction by using the actual four-vertex path and three complementary pairs of incidence patterns in the physical graph. [Original outstanding price domains](https://github.com/tharunekam/math-work/commit/9fcdeb41c5af172f691d4fb0f7a00aa0c1b6e37e) · [Razborov, Theorem 3.6 and proof in §4.5](https://arxiv.org/pdf/2104.09406)

In particular, for $3/8\le a\le2/5$, a strictly sparse half exists on these flags whenever $b,t>0$ and
$$
2/5-a\le \frac{125}{16} b^2 t^2 .
$$
Indeed, writing $x=2/5-a$, the term $ah/2$ is $1/50+3x/20-x^2/2$, and $3/(16a^2)\ge75/64$. If $a=2/5$ and all twelve sites have positive mass there is always strictness. This yields an unconditional upper strip on the full twelve-vertex target. With $\eta=2^{-2^{2062}}$ from the original coordinate-neighbourhood theorem, every normalized weighting on mask 22526 with maximum independent mass at least $2/5-(125/16)\eta^4$ has a half of cost at most $1/50$. If a coordinate is at most $\eta$ use that theorem. Otherwise $b,t\ge\eta$ when $3/8\le a\le2/5$. The 79 previously closed representatives cover the cases without the specified exceptional maximum, and the ordinary large-independent-set bound covers $a\ge2/5$ regardless of the maximum. The simultaneous strict conclusion above concerns the three exceptional price flags. [Actual coordinate neighbourhood and its equality criterion](https://github.com/tharunekam/math-work/commit/b897e8ccf6d84e6bd0a12f475b08273755fbacf3)

## Costs and complementary independent sides

For an outside vertex let its price denote its total neighbour mass in $I$. The physical neighbours within $I$ are as follows.

| Outside site | Neighbours in $I$ |
|---:|---|
| 1 | 4, 5, 8 |
| 2 | 5, 8 |
| 6 | 3, 10 |
| 7 | 3, 4, 10 |
| 9 | 3, 4, 5, 8, 10 |
| 12 | 3, 4, 5 |
| 14 | 8, 10 |

The four outside edges are $1$–$6$, $6$–$2$, $2$–$7$ and $12$–$14$. Site 9 has no outside neighbours. Write $l$ for the price of 2 and $r$ for that of 6. Then $l+r=a-b$, the prices of 1 and 7 are $a-r$ and $a-l$, and the prices of 12 and 14 sum to $a$. Choose the cheaper of 12 and 14 as $j$. Both $\{1,2,j\}$ and $\{6,7,j\}$ are independent and have mass at least $1-2a=2h$. Indeed the complement of either within the outside vertices consists of the opposite path side, the other of 12 and 14, and site 9, all independent, so it has mass at most $a$.

The cost of adjoining independent mass $h$ to the full independent $I$ is the integral of its particle prices. Put $\delta_l=a/2-l$ and $\delta_r=a/2-r$; their sum is $b$. Denote the larger by $\delta_+$ and the smaller by $\delta_-$. One of 2 and 6 therefore has discount at least $b/2$ relative to price $a/2$, and has weight at least $t$. Call it $v$. When $v=6$, use the side $\{6,7,j\}$. When $v=2$, use $\{1,2,j\}$. The other path vertex on the chosen side has price $a/2+\delta_-$.

If $\delta_-\le bt/(4h)$, form the additional mass $h$ from this side using at least $t$ from $v$. Its minimum available mass is $2h$. The gain below $ah/2$ is at least $bt/2-h\max(0,\delta_-)\ge bt/4$, which exceeds or equals $3b^2t^2/(16a^2)$ since $b\le a$, $t\le h\le a/3$.

Suppose instead that $\delta_->bt/(4h)$ and $bt>0$. Both 2 and 6 are strictly below $a/2$, and both 1 and 7 are strictly above. Let $L$ comprise the outside sites of price at most $a/2$. Its only possibilities are 2, 6 and the cheaper members of $\{12,14\}$. If any independent subset of $L$ has mass at least $h$, one can obtain an independent half extension with at least $t$ from 2 or 6. An independent subset using either already allows that amount, after adjusting its fractional fill. A subset using neither can have at most one of 12 and 14 and can be enlarged by either 2 or 6. Its gain is at least $t\delta_->bt^2/(4h)\ge3b^2t^2/(16a^2)$.

## Uniformly bounding the cheap initial case

This argument also handles the choices not covered by those two direct fills. If $bt=0$, the estimate reduces to the ordinary large-independent-set inequality. Assume $bt>0$. If some occupied outside site has price at most $h$, there is one among $2,6,12,14$. A cheap site 1 implies an equally cheap or cheaper site 2, and a cheap site 7 implies the same for 6. These sites are occupied when $t>0$, while site 9 has price $a>h$. Starting with $I$, add as much of the chosen site as possible up to total mass one half. Its loops and twin edges are absent so its own marginal cost stays fixed as it is added. It supplies at least $t$ mass. Continue adding inexpensive sites, with current marginal price at most $h$, until the half is complete or every remaining occupied site costs more than $h$. Finite weights, including arbitrary real weights, allow exhaustion of one site per step.

A completed half costs at most $h^2$. This gains $h(a/2-h)\ge h/16\ge3t^2/16$ for $3/8\le a<1/2$, enough since $b\le a$. Otherwise call the enlarged set $B$ and let its mass be $u\ge a+t$. Its internal cost is at most $h(u-a)$. Write $k=1/2-u$, $d=h+k=1-a-u$, and let $p_y$ be each remaining site's neighbour mass in $B$. The sites with $p_y>u/2$ are independent, since any two have a common neighbour of positive mass within $B$. Thus one can select mass $d$ as a fractional subweight $D$ of the remaining sites with $h<p_y\le u/2$.

If a vertex of $B$ has at least $k$ mass of neighbours in $D$, filling $k$ from those independent neighbours costs at most
$$
V(u)=h(u-a)+uk/2.
$$
Here $V(a)=ah/2$, $V'(a)=3/4-2a\le0$ and $V''=-1$. The gain is at least $(u-a)^2/2\ge t^2/2$.

In the remaining case choose a random vertex of $B$ according to its normalized weight. Take all its $D$-neighbours $E$ of mass $e<k$ and the fraction $(k-e)/(d-e)$ of $D-E$, together with all of $B$. The resulting selector has mass one half. There are no edges inside $E$. The fill in $D-E$ contributes at most $(k-e)^2/4$ in internal unordered energy by weighted Mantel. Edges between it and $E$ cost at most $e(k-e)$. Its edges to $B$ cost at most $(u/2)(k-e)$. The unscaled edges from $E$ to $B$ have expectation $\sum_y D_y p_y^2/u$. Put $X=\mathbb E[e]=\sum_yD_y p_y/u$. By $(p_y-h)(u/2-p_y)\ge0$ and by $\mathbb E[e^2]\ge X^2$, the expected cost is at most
$$
h(u-a)-dh/2+uk/2+k^2/4+(h+k/2)X-3X^2/4.
$$
Since $X\le d/2$, the derivative in $X$ is at least $(u-a)/4\ge0$. Substitute $X=d/2$ and call the resulting bound $U(u)$. Direct expansion gives $U(a)=ah/2$, $U'(a)=(1-3a)/2\le-1/16$ and $U''=-3/8$. The resulting gain is at least $(u-a)/16\ge t/16\ge3t^2/16$ because $t\le1/8$. Every cheap initial case therefore gives the required improvement.

## The remaining positive quadratic deficit

The remaining outside sites start above price $h$, and no independent subset of $L$ reaches mass $h$. The high-price set outside $L$ is independent by the same common-neighbour argument applied to $I$. Thus $L$ has mass at least $1-2a=2h$. Take $D$ of mass $2h$ from $L$, including at least $t$ of the site $v$ discounted by $b/2$. All $I$-neighbourhoods in $D$ are independent and have mass below $h$. Apply the preceding random-neighbourhood calculation directly with $B=I$, $u=a$, $k=h$ and $d=2h$. Its expression simplifies identically to
$$
\frac{ah}{2}-\frac34(h-X)^2,\qquad X=\frac{\sum_yD_y p_y}{a}.
$$
The discount at $v$ gives $h-X\ge bt/(2a)$. Thus at least one physical half has cost at most $ah/2-3b^2t^2/(16a^2)$, as claimed.

## Original arithmetic check

The companion verifier reconstructs all four outside edges, the seven physical neighbour lists, all independent sets of the original graph and the nine symbolic identities in the proof. It also separately exhausts original half endpoints on 97 rational weightings. For example in physical order the integer capacities $(101,100,1,199,1,100,98,100,1,99,100,100)/1000$ have $a=2/5$ and $t=1/10$. The proved strict saving is $118803/256000000$. The upper bound is $5001197/256000000$; the separately enumerated minimum is $1/100$. The theorem and all its true-weight quantifiers follow from the construction above. The finite samples audit the physical interpretation.
