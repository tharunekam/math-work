# Part sizes at equality in the finite complete-multipartite orientation bound

Let $n=3Q-t$, $t\in\{0,1,2\}$, and take $Q\ge3$. This concerns ordinary subfamilies of the complementary Fon-der-Flaass construction on an oriented complete multipartite graph with no alternating directed four-cycle. It describes part sizes. The orientations or hypergraphs need not be unique.

| $t$ | Possible sorted nonempty part sizes at equality |
|---|---|
| $0$ | $(Q,Q,Q)$, $(Q+1,Q,Q-1)$ |
| $1$ | $(Q,Q,Q-1)$, $(Q+1,Q-1,Q-1)$, $(Q+1,Q,Q-2)$ |
| $2$ | $(Q,Q-1,Q-1)$, $(Q,Q,Q-2)$, $(Q+1,Q-1,Q-2)$ |

## Necessity

Use the integer bound and its notation $E,F$ from the accompanying finite derivation, Git blob `a3019868b6c499f17aa923de07d43ba5fcc9b41d`. The all-small branch is strict. In the one-large-part branch with no pair of combined size $2Q$, the estimates are strict unless $t=2$ and $A=0$. Indeed, for $A>0$ the lower bound in that argument is at least $A(3Q-A-2)>0$. At $t=2,A=0$ equality requires $F(y)/y=Q+1$ for every remaining positive $y$, hence $y=Q-1$. Their total is $2(Q-1)$.

In the large-pair branch, take the two largest parts $Q+A,Q+B$ and put $T=A+B+t$. Their remaining vertices have total size $Q-T$. Two positive remaining parts merge at a strictly smaller cost, since $F(x)+F(y)-F(x+y)=3xy(2Q-x-y)>0$. Thus there is at most one other nonempty part. Equality in the last scalar step requires $(A^3-A)+(B^3-B)=0$. Since the integer function $u^3-u$ strictly increases outside $\{-1,0,1\}$, this forces $A+B=0$ or both $A,B\in\{-1,0,1\}$. For $A+B=0$ the ordering of the remaining size gives $A\le t$.

The reverse topological order on the two largest parts forces $T\le2$ at equality. If the first two vertices lie in one part, the second has zero outneighbors among earlier vertices and its quadratic cost strictly exceeds the lower estimate for $T\ge3$. If they lie in different parts, the third vertex has at most one outneighbor among those two, again giving strict excess at $T\ge3$.

Two residual integer possibilities require one more argument.

- For $t=0$ and sizes $(Q+1,Q+1,Q-2)$ the equality budget is $E=2$. The first vertex in reverse order has outdegree at most $Q-2$, which uses the whole budget. All remaining degrees are $Q-1$ or $Q$. The pair count gives $\sum_i(Q-d_i)=3$. If the first two vertices have the same colour, both have degree at most $Q-2$. Otherwise the second and third vertices both have degree at most $Q-1$. Either conclusion contradicts equality.
- For $t=2$ and sizes $(Q+2,Q-2,Q-2)$ the budget is again $E=2$. Every reverse order of the large part with either one of the small parts has a first vertex of degree at most $Q-2$. It must be the unique such vertex, shared between both choices and hence in the large part. That vertex sends no arcs to either small part. Its degree is zero, contradicting its exact degree $Q-2>0$.

The eight table entries are all the remaining sorted possibilities.

## Sufficiency

Use a directed cycle $X\to Y\to Z\to X$. For the three balanced shapes keep all these directions. For each other row choose $X$ to be the first block, with sizes $(a,b,c)$ in the displayed order. Mark one vertex $v\in X$ and reverse every arc incident to $v$. Between any two blocks the outneighbor sets on each side are nested, so there is no alternating directed square. The outdegrees are $c$ at $v$, $b$ at the other $a-1$ vertices of $X$, $c+1$ on $Y$, and $a-1$ on $Z$. Substitution gives the required equality $3E+\sum F(b_j)=t(Q^2-1)$. Taking all admitted ordinary triples realizes the number of edges.

The full labelled construction, its degrees, the absence of alternating squares, and the exact hyperedge count have been independently checked for every listed shape at $3\le Q\le25$ (184 examples). The all-orders derivation here is a mathematical argument. The new equality classification still awaits a Lean kernel verification. The finite replay is Git blob `f736aebe2be5a1b1149bb48a7f27e4a4afe43ffe`, and its output is `d498f647dfc0504c1266ea2ed1f9b58c4bf5d725`.
