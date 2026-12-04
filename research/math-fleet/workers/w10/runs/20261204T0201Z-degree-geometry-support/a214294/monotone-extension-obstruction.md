# A214294. Necessary conditions for extending an optimal V-pentomino packing

A legal V-pentomino consists of the cells in a row of three and a column of three meeting at a common endpoint. Each copy is connected through shared cell edges and has Chebyshev diameter two. The allowed placements on a square are unrestricted and pairwise disjoint. The published problem asks whether the maximum number of placements equals $\lfloor(n^2-12)/5\rfloor$ for every $n\ge17$. Equality would leave $H(n)=15,16,14,14,16$ uncovered cells for $n\equiv0,1,2,3,4\pmod5$, respectively. [OEIS A214294](https://oeis.org/A214294) · [Problem and public proof notes](https://www.lefttosolve.com/p/oeis-a214294/agent.txt)

## Obstruction to extensions that preserve the old tiles

Embed an $n\times n$ square $S$ as an axis-aligned subsquare of an $N\times N$ square $T$. Suppose the packing in $S$ is saturated, meaning that no additional copy fits in its uncovered cells. Let $U$ be its uncovered cells. A new tile in $T$ that retains every old tile must meet $T\setminus S$: otherwise it could have been added in $S$.

Let $Z$ be the union of two subsets of $U$:

- all components of $U$ (under edge adjacency) that do not meet the perimeter of $S$;
- all cells whose Chebyshev distance to the perimeter of $S$ is at least two.

Every cell of $Z$ stays uncovered in any extension retaining the old tiles. For the first assertion, a new V covering an old hole has an edge-connected path from that hole to its first cell outside $S$. Every preceding cell on that path is an old hole, and its last old cell is on the perimeter. For the second assertion, a hole two layers in from the perimeter is at Chebyshev distance at least three from every cell outside $S$.

If $N-n\ge17$, at least three of the four $9\times9$ corner windows of $T$ lie wholly outside $S$. Indeed the two horizontal margins sum to at least 17, so at least one is 9 or larger. Both corner windows incident to that side are outside $S$. A vertical margin of 9 or larger contributes a third distinct corner. If all four margins are at least 9, all four lie outside. For $n\ge17$ the windows in question are disjoint.

The public problem brief reports the unrestricted local bound of two holes in each such window, allowing tiles to cross its two internal edges. **Conditional on that reported local bound**, every retained-tile extension has at least $|Z|+6$ holes, or $|Z|+8$ when all four windows lie outside. In particular an extension from the conjectured optimum at $n$ to the conjectured optimum at $N$ must fill at least $H(n)-H(N)+6$ previously uncovered cells, or $H(n)-H(N)+8$ in the four-window case. If $N\equiv n\pmod5$, it must fill at least six, respectively eight. These bounds apply to any chain of retained-tile extensions once its total side increase reaches 17.

## An elementary bound on moving isolated boundary holes

Let $I$ be any set of isolated holes along one side of $S$, all at least two cells away from either incident corner. Here isolated means no edge-neighbor in $S$ is also a hole. For a new V to fill $h\in I$, its intersection with the old square must consist of $h$ alone. Indeed $S$ cuts this V by a single half-plane near $h$; its row-and-column shape makes each nonempty half-plane intersection edge-connected. Equivalently, a cell of the V adjacent to $h$ has to lie directly outward, so $h$ is a terminal tip and its entire length-three arm points in the outward normal direction. Its elbow is two cells outward; at that fixed distance its other arm is a length-three tangential interval with the coordinate of $h$ as an endpoint.

Consequently if an extension fills $k$ such isolated holes with tangential coordinates in $[a,b]$, the associated intervals are disjoint and contained in $[a-2,b+2]$. Thus $3k\le b-a+5$. In particular an extension cannot fill all four holes at tangential coordinates $a,a+2,a+4,a+6$, even if every cell outside the old square is available. This inequality follows directly from the shape and needs no corner certificate.

These conditions can audit a proposed general construction before any large-board computation. They do not exclude a construction that rearranges tiles in the old square or a different packing of the larger board. For $n=35$, the conjectured 242 tiles leave 15 holes. The independent SAT argument attacking that single board still needs every remaining budget case plus its semantic implication for arbitrary packings; the extension inequalities do not establish that disproof.
