# Sharp three-layer path count with prescribed root degree

## Status and scope

This is an ordinary mathematical proof with independently enumerated finite
checks. It has not yet been formalized in Lean. It concerns increasing paths
in a square-free subgraph of a Boolean cube. It does not prove Erdős 86 or a
new asymptotic density bound. Its useful conclusion is an exact finite local
inequality, together with a construction showing precisely why that local
statistic alone has an asymptotic barrier at 2/3.

Separately, `GeodesicWitness6.lean` encodes a six-dimensional graph having 73
surviving antipodal increasing paths. Its original source uses only trusted
kernel `decide +kernel`; the parent verification agent owns the checker run.
The 73 is a lower bound for the maximum, not an optimum assertion.

## Definitions and theorem

Identify cube vertices with subsets of an m-element set. Orient every edge
upwards, from S to S union {i}. A retained graph is square-free if no face
S, S+i, S+j, S+i+j has all four edges retained. Every four-cycle in a cube is
such a face.

Let P_3 be the number of retained paths of length three starting at the empty
set, with arbitrary terminal three-element set. Suppose exactly d of the m
root edges are retained, where 0 <= d <= m. Define

    T(2r)   = r(r-1)^2,
    T(2r+1) = (2r+1)r(r-1)/2.

Then

    P_3 <= d * binom(m-1,2) - T(d).

For every m >= 3 and every d between 0 and m, equality is attained by a
square-free graph whose only edges are in its first three layers.

## Upper bound

Let A be the set of d open root directions. On A form a partial tournament
D: put the arc i -> j when the edge {i} -> {i,j} is retained. Opposite arcs
cannot both occur, because the two root edges are retained and would complete
a square. Let B be the number of pairs in A having neither arc.

For a terminal triple U, let r = |U intersect A|.

* If r=0, no root-to-U path survives.
* If r=1, at most one survives: two would complete the square above the sole
  open singleton.
* If r=2, at most two survive, by applying the same observation separately to
  each open singleton.
* If r=3, each surviving path uses a distinct directed edge of D[U], so there
  are at most e(D[U]) paths. When D[U] is a complete transitive tournament,
  its source has two outgoing arcs. Keeping both corresponding terminal
  edges would complete a square, so in this case there are at most two paths,
  one fewer than e(D[U])=3.

Let tau(D) count the triples inducing complete transitive tournaments. The
baseline contribution r, summed over all terminal triples, is
d*binom(m-1,2). Each missing pair of A occurs in d-2 all-open triples. Thus,
for d >= 2,

    P_3 <= d*binom(m-1,2) - (d-2)B - tau(D).                 (1)

Complete D arbitrarily to a tournament K on A. A transitive triple newly
created by the completion contains at least one previously missing pair.
There are at most (d-2)B such triples, even if a triple is counted more than
once. Therefore

    tau(K) <= tau(D) + (d-2)B.

Combining this with (1) gives

    P_3 <= d*binom(m-1,2) - tau(K).

For d=0 or d=1 the desired result follows directly from the r=0 and r=1
cases, so no expression with a negative d-2 is needed.

Every transitive triple of a tournament has a unique source. Consequently

    tau(K) = sum_v binom(outdegree_K(v),2).

The d outdegrees sum to d(d-1)/2. Convexity of x*(x-1)/2 on integer arguments
shows that their displayed sum is minimized when they differ by at most one.
For d=2r+1 all degrees are r, giving (2r+1)r(r-1)/2. For d=2r half are r and
half are r-1, giving r(r-1)^2. These sequences are realized: take the regular
cyclic tournament of odd order, and for an even order delete one vertex from
the next odd order. Hence tau(K) >= T(d), proving the inequality.

For a complete root tournament the exact variance identity is also useful:

    tau(K) = d(d-1)(d-3)/8
             + (1/2) sum_v (outdegree_K(v) - (d-1)/2)^2.

Thus an unbalanced root tournament forces an additional explicit path loss.
The rounding correction in the minimum variance is zero for odd d and d/4
for even d.

## Equality construction

Choose a set A of d open root directions and a balanced tournament K on A.
Retain the root edges precisely in A. Above each singleton i in A, retain
the edge adding j if either j is outside A or the arc i -> j lies in K.
Above singletons outside A retain no edge. Root-level squares are absent.

The terminal edges into different three-element sets can be chosen
independently. For each terminal triple U use the following prescription.

* No open root direction: retain no terminal edge.
* Exactly one, i: choose one of the two pairs containing i and retain only
  the terminal edge from that pair. This gives one path.
* Exactly two, i and j, with i -> j, and a closed direction k: retain the
  terminal edge from {j,k} and exactly one of the terminal edges from {i,j}
  and {i,k}. This gives two paths and blocks the only possible square above i.
* Three open directions forming a directed cycle: retain all three terminal
  edges. Every singleton has only one outgoing pair edge, so no square is
  created. This gives three paths.
* Three open directions forming a transitive tournament, with source i and
  the other directions j,k: retain the terminal edge from {j,k} and exactly
  one of the terminal edges from {i,j} and {i,k}. This gives two paths and
  blocks the only possible square above the source i.

All possible squares lie between layers 0 and 2 or between layers 1 and 3.
Both types have been checked. The construction has one path per open root
direction in each terminal triple, except for a loss of one in each
transitive all-open triple. It therefore attains the stated upper bound.

It also has the exact lower path counts

    P_1 = d,
    P_2 = d(m-1) - binom(d,2),
    P_3 = d*binom(m-1,2) - T(d).

## Exact recurrence for a larger cube

Fix a square-free graph in an n-cube with a distinguished root. Let P_t count
all retained increasing paths of length t from that root, counting different
orders separately even when their terminal vertices agree. Put

    p_t = P_t / (n)_t,

where (n)_t is the falling factorial. At depth t, let m=n-t. A terminal
vertex S is weighted by the number w(S) of retained paths reaching it; let
d(S) be its retained degree in the remaining directions.

Applying the sharp three-layer theorem above every S gives, for m >= 3,

    P_(t+3) <= binom(m-1,2) P_(t+1) - sum_S w(S) T(d(S)).    (2)

This involves only actual cube neighborhoods. It makes no assumption that
the extremizers in different neighborhoods are globally compatible.

Extend T to the nonnegative reals by linear interpolation between integers.
This extension is convex. Indeed, its consecutive slopes are

    T(2r+1)-T(2r)   = 3r(r-1)/2,
    T(2r+2)-T(2r+1) = r(3r+1)/2,

and these are nondecreasing. If P_t>0 and q=p_(t+1)/p_t, weighted Jensen gives

    p_(t+3) <= p_(t+1)/2
                 - p_t*T(m*q) / [m(m-1)(m-2)].             (3)

If P_t=0, all later path counts are zero and there is nothing to prove.

Uniformly for 0<=q<=1 and m tending to infinity, T(m*q)/m^3 tends to q^3/8.
Thus the limiting form of (3) is

    p_(t+3)/p_t <= q/2 - q^3/8.

The constant-ratio equality is lambda^3=lambda/2-lambda^3/8, whose positive
solution is lambda=2/3. This is an explanation of a local-statistic barrier,
not by itself a complete proof of an asymptotic bound for all path sequences.

The barrier has actual local witnesses. Set m=3r,d=2r in the equality
construction. Then

    P_1 = 2r,
    P_2 = 4r^2-r,
    P_3 = 8r^3-7r^2+r.

Dividing by (3r)_1,(3r)_2,(3r)_3 respectively gives limiting normalized
survivals 2/3,(2/3)^2,(2/3)^3 simultaneously. Therefore a strict improvement
at this scale must exploit additional statistics or compatibility between
overlapping neighborhoods, such as the extra-loss structure in the prior
fleet note1112729. It cannot come from decreasing this sharp three-layer
right-hand side while keeping only m and d.

## Finite checks and six-cube witness

`check_finite_results.py` uses only the Python standard library. It performs:

* Enumeration of all 240 two-faces of the six-cube witness, with no complete
  retained face.
* Enumeration of all 720 coordinate permutations, with exactly 73 retained
  antipodal paths, independently agreeing with vertex dynamic programming.
* Exhaustion of all labelled tournaments of orders 0 through 6, confirming
  the displayed minimum transitive-triple formula on those orders.
* Construction and face/path verification for every 3<=m<=10 and 0<=d<=m,
  giving 60 sharp-construction checks.

Command, relative to the shared workspace root:

    python3 w33-research/geodesics/check_finite_results.py

The command exited zero. The detailed integer receipt is `finite-checks.json`.
The six-cube witness has 118 retained edges. Its raw MILP search receipt is
`m6-first.json`: the run hit its time limit and its solver upper bound was
296, so it supplies no useful optimality certificate. The independently
checked feasible witness, and only that witness, establishes M(6)>=73.

No claim that this witness is previously unknown is made. In particular,
failure of a bound of the form M(k)<=k!*(2/3)^k at a small fixed k is not a new
obstruction; already the smallest dimensions refute such a uniform version.
