# Logarithmic factors in the pentagon-depth bounds

Let G be a finite C₄-free graph with n vertices and independence number a≥1. Triangles are allowed. Let P₀ mean that G is pentagon-free and let P_(k+1) mean that every genuine pentagon-opposite set induces a graph in P_k. There is one absolute constant C such that for every k≥0,

    n ≤ C a^(2−1/(2·3^k)) / log(2+a)^(2−1/3^k),     G∈P_k.             (1)

The polynomial saving is conditional on the depth. The limiting logarithmic bound for arbitrary four-cycle-free graphs agrees with the classical upper estimate of Caro, Li, Rousseau and Zhang. The calculation below is independent of that result. See Sudakov, “A note on odd cycle-complete graph Ramsey numbers,” page 1. https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i1n1/pdf

## From local occupancy to an average-degree bound

The uniform-independent-set calculation in multilayer_label_lift.md gives, for a C₄-free graph of order m and maximum degree at most D≥1,

    α ≥ (m/(2D)) min{D/(2^T+1), T/6}       for every integer T≥1.

For D≥16 use T=floor(log₂(D)/2), and handle smaller D by greedy coloring. Thus for some universal c>0, α ≥ c m log(2+D)/(1+D). For a graph of average degree t remove all vertices of degree larger than 2t; at least half remain and their maximum degree is at most floor(2t). Adjusting c gives

    α ≥ c m log(2+t)/(1+t).                                         (2)

If the degeneracy of G is D, every subgraph can be peeled at degree at most D and therefore the graph has at most Dn edges. Applying (2) and monotonicity of log(2+x)/(1+x) yields

    n ≤ K a (1+D)/log(2+D)                                          (3)

for an absolute K. The function (1+x)/log(2+x) is increasing for x≥0.

## The induction

Write b=log(2+a). For P₀, the second-sphere matching argument gives D≤1+sqrt(2a−1), so (3) gives n≤K₀a^(3/2)/b. This is (1) at depth zero.

Suppose (1) holds at depth k, with exponent pair (p,q) and coefficient C≥1. Throughout all depths 3/2≤p≤2 and 1≤q≤2. The function x^p/log(2+x)^q is increasing for x≥1 in these ranges. Indeed x/((2+x)log(2+x))≤1/2, using log y≥2(1−2/y) for y≥3 (its minimum difference occurs at y=4). The logarithmic derivative with respect to log x is at least p−q/2≥1/2.

Choose a nonempty induced H realizing degeneracy D=d, and a minimum-degree vertex v of H. Every opposite child in H is in P_k with independence number at most a. Write L for the largest number of pentagons through an edge of H. The uniqueness of the opposite-to-pentagon correspondence and the preceding monotonicity give L≤C a^p/b^q.

For all sufficiently large a, if d>a^(3/4), the exact distance-two sphere about v has M≥d(d−2)≥d²/2 vertices. Write t for its average degree. The random-order local-minima argument gives t+1≥M/a, so log(2+t)≥c₁ b. The matching inside each branch and the pentagon count across branches give t≤1+dL/M, as established in four-cycle-free-pentagon-hierarchy.md. Applying (2) to the sphere shows

    M ≤ K₁ a(2+dL/M)/b.

As M≥d²/2, this implies d³≤K₂ a(d+L)/b. We also have d≤2a. Uniformly in p,q, the quantity a^p/b^q dominates a for all sufficiently large a. Therefore

    d³ ≤ K₃(1+C) a^(p+1)/b^(q+1).

Since d>a^(3/4), (3) now gives

    n ≤ K₄(1+C)^(1/3) a^((p+4)/3)/b^(1+(q+1)/3).

If d≤a^(3/4), greedy coloring gives n≤a(d+1)≤2a^(7/4) for a≥1. This is bounded by an absolute constant times the same target, since (p+4)/3≥11/6 and the logarithmic exponent is at most two. The range of bounded a is uniform as well: d≤2a and n≤a(2a+1).

The parameter updates are p→(p+4)/3, q→(q+4)/3. Their initial values 3/2 and 1 give exactly (1). All constants above are absolute. Taking C sufficiently large to dominate the base constant and K₄(1+C)^(1/3), and absorbing the two elementary ranges, gives one coefficient for every k.

Every nonempty opposite child loses at least one unit of independence because a pivot endpoint can be added to a child independent set. Consequently each finite graph is in P_k for all sufficiently large k. Letting k grow in (1) gives n≤C a²/log(2+a)². The depth-dependent multiplier relative to this scale is (log(2+a)/sqrt(a))^(1/3^k), and can approach one for unbounded k. A fixed positive exponent in the original Ramsey problem still requires additional information.
