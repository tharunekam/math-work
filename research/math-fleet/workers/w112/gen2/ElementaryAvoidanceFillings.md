# Integral fillings while forbidding a small family of ridges

Let a ridge have $n$ vertices and put $k=m-n$. A top face has $n+1$ vertices. A simplex avoids a family if it contains no member of the family. This argument supplies the integral filling hypothesis in W112's CoverAssembly module on the original vertex set.

## Removing one ridge

Let $z$ be a ridge cycle that vanishes on the forbidden family $R$, and $f$ a top chain with boundary $z$ avoiding some previously processed ridges $P$. To process a further ridge $r$, form a graph on the vertices $v\notin r$ for which $r+v$ avoids $P$. Join $v,w$ if $r+v+w$ avoids $P$. Here $+$ denotes adjoining the displayed distinct vertices. Assign each vertex the signed coefficient $g(v)=[r+v:r]f(r+v)$. Its sum is $z(r)=0$.

An edge $v,w$ supplies the actual oriented boundary of the simplex $r+v+w$ as an allowable modification to $f$. The changes in $g(v)$ and $g(w)$ are opposite units. Exactly two terms contribute to the coefficient at $r$ in the boundary of this boundary, and both products of incidence signs are units. No other coordinate of $g$ changes. Every affected top face lies in $r+v+w$, so it avoids $P$.

If the exterior graph is connected, choose a rooted spanning tree. At each leaf add an integer multiple of the edge boundary to zero the leaf coefficient and transfer its value to the parent. The final root coefficient vanishes because the total is zero. An empty graph needs no changes. The new filling avoids $P\cup\{r\}$. Begin with any integral filling of $z$ in the full simplex, for instance by coning.

## Fewer than $k$ forbidden ridges

For another ridge $s\ne r$, the difference $s\setminus r$ is nonempty. It forbids one exterior vertex when it is a singleton, or one edge when it is a pair. Larger differences have no effect on this graph. Deleting $k-h$ vertices requires at least $k-h$ distinct earlier ridges. Disconnecting the $h\ge2$ surviving vertices also requires deleting at least $h-1$ crossing edges of a nontrivial cut in the complete graph. Each such pair requires a distinct earlier ridge, and none of these is a singleton blocker. Disconnection costs at least $k-1$ earlier ridges. If $|R|<k$, every removal therefore preserves an integral filling.

## Exactly $k$ forbidden ridges

Suppose $k\ge2$. Only the final removal can have a disconnected exterior graph. If so, the $k-1$ earlier ridges exactly account for the $k-h$ deleted vertices and the crossing edges of a cut on $h$ remaining vertices. A cut of size $h-1$ in a complete graph separates a single vertex $c$ from the other $h-1$ vertices, because $a(h-a)=h-1$ forces $a=1$ or $h-a=1$. Each earlier ridge accounts for exactly one blocker. Each noncentral exterior vertex $x\ne c$ therefore occurs in the difference $s\setminus r$ of exactly one earlier ridge, either as a deleted singleton or on the unique crossing pair $\{c,x\}$. Consequently $x$ lies in just that one member $s$ of $R$. Every member other than the last ridge owns such a private vertex.

If $R$ misses a vertex, the common-apex filling applies. If it covers the vertex set but has a nonessential member $s$, choose any *different* ridge last. A disconnected exterior graph would give a private vertex for $s$, contradicting its nonessentiality. The induction again gives an integral avoidance filling.

For a minimal cover, choose a private vertex $x_i\in r_i$ for each of the $k$ ridges. Write $X_0=\{x_1,\ldots,x_k\}$ and $Y=V\setminus X_0$. Since $V\setminus r_i$ has size $k$ and contains the $k-1$ other private vertices, it equals $(X_0\setminus\{x_i\})\cup\{y_i\}$ for some $y_i\in Y$. The $y_i$ cannot all coincide because $R$ covers $V$.

Enlarge the forbidden family by $Y$, and process $Y$ first. Whenever $r_i$ is processed, $Y\setminus r_i=\{y_i\}$ already deletes the exterior vertex $y_i$. A previously processed $r_j$ has difference $\{x_j\}$ if $y_i=y_j$, or $\{x_j,y_i\}$ otherwise. The latter pair already meets a deleted vertex. The induced graph on surviving vertices is complete. The same integral transport gives fillings avoiding the enlarged family.

The central ridge belongs to no old top simplex because each $Y+x_i$ contains $r_i$. For each $i$ choose $j$ with $y_i\ne y_j$. The top face $r_i+x_j$ has just the $r_i$ coordinate in the enlarged family. Add $Y+x_1$, whose only coordinates there are $Y$ and $r_1$, both signed units. These actual columns supply a triangular integral section. The abstract covering argument then gives the same-vertex extension when the original unused family covered all bad top faces. At $k=1$ the registered input already contains the unique possible top simplex.

## An ordering criterion for arbitrarily large covers

Suppose the forbidden ridges can be ordered so that the exterior graph at every step is nonempty and connected. The transport proof gives an avoidance filling. At each step, select a top coface of the new ridge using any surviving exterior vertex. This top simplex avoids all earlier ridges. It is distinct from the earlier selected top simplices, since each earlier simplex contains an earlier ridge. The restriction of these physical boundary columns to the ordered ridge coordinates is triangular, with diagonal entries equal to orientation signs. It therefore gives the integral section needed by the covering argument. This step permits arbitrary later-coordinate entries in each column.

In particular, join two forbidden ridges when their difference has at most two vertices. If this finite graph is $(k-2)$-degenerate for $k\ge2$, reverse a degeneracy deletion order. Every ridge then has at most $k-2$ earlier neighbors that can affect its exterior graph. The other earlier ridges cannot forbid either a vertex or an edge there. At least two exterior vertices survive, and the cut bound proves connectivity. Thus a covering family of unused ridges with this local ordering gives a same-vertex completion with no bound on the total size of the family. In the central-$Y$ ordering above all exterior graphs are also nonempty: at $r_i$ a vertex $x_j$ with $y_j\ne y_i$ always survives.

## Lean verification

The pinned Lean 4.33.1 kernel checked all 18 modules in the covering argument at source `891b69b3e992398911b707b82f4f206c6a840cd7`. This includes the signed transport, the exterior-cut count and borderline classification, the original-mesh integral sections, the ordering criterion, and the extension on at most $m-n$ unused covering ridges. The displayed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The raw packet contains the exact source of every checked worker module, the canonical statement and reduction, compiler commands, output and source digests. Its ZIP SHA-256 is `6ac55072f62c4ad15c90590394d7ab2c5bbc90111534c91f00a1348a9e1f7dbe`. [Cover bound](CoverBound.lean) · [Local criterion](LocalCover.lean) · [Checker receipt](https://github.com/tharunekam/math-work/blob/1b9d2daecf66bbe5e24b0a4c70c0084a4f0fe036/research/math-fleet/workers/w112/warm-cover-receipts/47503276438-1/r3-891b69b3e992398911b707b82f4f206c6a840cd7/receipt.json)
