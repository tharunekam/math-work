# Exact neighbor-degree profiles for square-free cube graphs

Fix a vertex of the Boolean cube $Q_n$, and suppose exactly $d$ of its incident edges are retained. Write $h_1\ge\cdots\ge h_d$ for the degrees of its retained neighbors in the full graph. The following describes all possible integer lists, even if the rest of the cube is unrestricted.

**Profile theorem.** A list with $0\le d\le n$ and $1\le h_i\le n$ occurs in a square-free spanning subgraph if and only if
$$
\sum_{i=1}^{j} h_i\le jn-\binom j2\qquad(0\le j\le d).
$$
One can realize it with no edges outside the root and its first layer of neighbors. This is a statement about one root; choosing allowed lists independently at different roots does not construct a common cube graph.

For necessity take any $j$ retained neighbors. Each pair completes a unique host square at the root. One of the two edges opposite the retained root edges must be missing. That missing edge together with the root determines the pair: its first-layer endpoint specifies one axis, and its edge direction specifies the other. Thus the $j$ neighbors have at least $\binom j2$ missing edges between them and the second layer, counted over the neighbors. Their missing capacities are $n-h_i$. The strongest inequality at each $j$ uses the largest $h_i$.

For sufficiency let $R$ consist of the $d$ chosen directions, and set $c_i=n-h_i$. Build a bipartite graph with one demand vertex per unordered pair in $R$ and $c_i$ slots for each axis $i$. Each pair sees every slot of its two axes. A family of demands whose endpoints use $W\subseteq R$ has at most $\binom{|W|}2$ members and sees $\sum_{i\in W}c_i$ slots. The displayed inequalities imply Hall's condition. Use distinct representatives to assign each pair to one of its endpoints without exceeding its capacity. Retain precisely the $d$ chosen root edges. At leaf $\{i\}$ omit its outward edge to $\{i,j\}$ whenever the pair is assigned to $i$. Add arbitrary omissions at that leaf to use exactly $c_i$ of its $n-1$ outward edges, keeping the rest. No other edges are needed. A face at the root is broken by an omitted root direction or by its assigned omission. Every other face has a vertex in layer three or higher, where all incident edges are absent. This also covers $d=0$ and $n=0$.

## Exact comparison with other feasible stars

Hold all edges except those incident to the root fixed. A set of proposed root directions is feasible exactly when it contains no pair with *both* opposite edges retained. The initial retained set $R$ is feasible. Let $k=n-d$. If $k>0$, define the gap to be $d$ minus the largest size of any feasible star that uses at least one direction outside $R$. Over all square-free realizations of a feasible list, the **maximum possible gap** is
$$
\left\lfloor\frac{\sum_{i=1}^{d}\min(h_i-1,k)}{k}\right\rfloor-1.
$$
In particular, a maximum feasible star occurs with this list if and only if the numerator is at least $k$, and a unique maximum occurs if and only if it is at least $2k$. When $k=0$ the retained star is automatically the unique maximum. When $d=0< n$ the formula gives $-1$.

For each omitted axis $a$ let $b_a$ be the number of conflicts it has with $R$. Keeping $a$ and every member of $R$ that does not conflict with it makes a star of size $1+d-b_a$. Each conflict involving $i\in R$ needs a retained outward edge from $\{i\}$ towards the omitted label, and this leaf has at most $g_i=\min(h_i-1,k)$ such edges. Hence $\sum_a b_a\le\sum_i g_i$, giving the upper bound.

Start with the Hall realization. At each $i\in R$, keep exactly $h_i-1-g_i$ of the already retained outward edges toward other members of $R$; at least that many are available. Put exactly $g_i$ outward edges toward distinct omitted directions. Choose these subsets in consecutive runs of a single repeating cyclic list of the $k$ omitted labels, continuing the cursor between rows. The column counts differ by at most one. At every omitted-axis leaf retain all its outward edges. The root and retained-neighbor degrees are unchanged and there is still no square: a face containing an omitted root edge is safe, each retained pair preserved a previously missing edge, and edges stop in layer two. Now the omitted directions form a conflict clique; each omitted direction conflicts with exactly its selected retained rows. Each competitor using an omitted direction has size at most $1+d-\min_a b_a$, attained by keeping all the available nonconflicting retained axes. This proves optimality.

## Consequences at every vertex

For any nondecreasing convex function $\phi$ on $\{0,\ldots,n\}$, every square-free cube graph satisfies the pointwise inequality
$$
\sum_{y\sim_H x} \phi(\deg_H y)\le\sum_{r=n-\deg_H x+1}^{n}\phi(r).
$$
Indeed, for each threshold $a$, sum the profile inequality on the $j$ coordinates with $h_i>a$ and subtract $ja$. The result is at most $\sum_{t=0}^{d-1}(n-t-a)_+$, proving the bound for the positive-part functions $(h-a)_+$. Every nondecreasing convex function on the integer interval is a constant plus a nonnegative combination of these functions, by differencing its successive slopes. Summing over roots gives
$$
\sum_x \deg_H(x)\phi(\deg_H x)\le
\sum_x\sum_{r=n-\deg_H x+1}^{n}\phi(r).
$$
The local bounds are attained together by the profile $n,n-1,\ldots,n-d+1$. The same statement for arbitrary monotone functions fails even globally: in the three-regular square-free four-cube with mask `e7dbe77e`, the threshold function $\mathbf1_{h\ge3}$ gives $3$ on the left and $2$ on the right at every root. Thus the stronger acyclic transport theorem for all monotone tests does not follow from square-freeness alone.

At any root, at most $2(n-a)+1$ retained neighbors have degree at least $a$, since $j(n-a)\ge\binom j2$ for the selected $j$. Given root degree $d$ the best possible count is exactly $\min(d,2(n-a)+1)$ for $1\le a\le n$: give that many neighbors degree $a$ and the remaining ones degree $1$, then use the profile theorem. Averaging gives $\Pr(\deg_H\ge a)\le[2(n-a)+1]/a$, excluding a positive limiting proportion of vertices of degree $(1-o(1))n$ in any square-free cube sequence. These constraints do not prove the half-density conjecture: a constant normalized degree $2/3$ already satisfies the limiting convex-test relaxation by Jensen on the interval $[1/3,1]$.

## Exact replay

Run `node neighbor_degree_profiles.js` and compare standard output to `neighbor_degree_profiles.json`. The script checks the matching criterion on every sorted list through dimension eight, builds both kinds of witness for every feasible list, and reads back the degrees, all faces, and the best competing star. An independent enumeration of every directed first-to-second-layer edge assignment through dimension four computes the optimal gap without the construction; for $n=4$ it checks 12,992 valid configurations and 29 profiles with $d<n$. It also checks the necessity and positive-part inequalities at every vertex of all square-free graphs through dimension three and reads the four-cube monotone counterexample directly. These are finite plain-integer checks; no Lean kernel result or unrestricted asymptotic bound is claimed.
