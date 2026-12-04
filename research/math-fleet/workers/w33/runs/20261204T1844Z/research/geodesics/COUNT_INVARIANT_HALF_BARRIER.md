# A global half-rate theorem for sublinear coordinate-class models

## Status and scope

This is an ordinary finite-dimensional linear-algebra proof, not yet a Lean
formalization. No novelty claim is made. It applies to arbitrary
count-dependent edge rules, including nonperiodic rules that vary with the
dimension. Its hypothesis is stronger than square-freeness of an arbitrary
cube graph, so it does not establish the target conjecture or a universal
half-rate bound for maximum antipodal geodesics.

The conclusion is stronger than a fixed finite-state calculation: if the
number of exchangeable coordinate classes is sublinear in the dimension,
then the maximum retained geodesic fraction has exponential rate at most1/2.

## 1. Exact count-invariance hypothesis

Identify Q_N vertices with subsets S of an N-element coordinate set.
Partition the coordinates into disjoint classes C_1,...,C_k of sizes
n_1,...,n_k. First discard any empty classes, so n_i>=1 and
N=n_1+...+n_k. Let

    count(S)=(|S intersect C_1|,...,|S intersect C_k|).

An increasing subgraph is **count-invariant for this partition** when there
exist bits a_i(x), defined for

    x in X=product_{i=1}^k {0,...,n_i},  x_i<n_i,

such that for every coordinate j in C_i not in S,

    edge S -> S union {j} is retained  iff  a_i(count(S))=1.

This is equivalent to invariance under all permutations of coordinates
within each class. The edge rule may depend arbitrarily on the entire count
vector; it need not be periodic, translation invariant, or independent of N.

Let P(G) count retained increasing geodesics from the empty set to the full
coordinate set. There are N! possible coordinate orders. The finite theorem
below assumes N>0. For N=0 the unique empty path has fraction1 and is handled
separately. Empty original classes play no role and never create a factor
0^0 or a zero weight.

## 2. Finite theorem

If the count-invariant graph is square-free, then

    P(G)/N!
      <= 2^(-N) product_{i=1}^k [exp(n_i)*n_i!/n_i^(n_i)]
      <= 2^(-N) exp(k) product_{i=1}^k n_i
      <= 2^(-N) (eN/k)^k.                               (1)

The first inequality is the principal estimate. Bounds exceeding1 in small
or highly fragmented partitions are simply uninformative; they do not
assert that a probability exceeds1.

Only square-freeness on pairs of coordinates belonging to the same class
is used. Excluding cross-class squares is unnecessary for this theorem.

## 3. Same-class square-freeness makes macrosteps matchings

Suppose x_i<=n_i-2. If a_i(x)=a_i(x+e_i)=1, choose a cube vertex with count
x and two distinct unused coordinates from C_i. Count-invariance retains
both possible first steps and both possible second steps, creating a square.
Therefore

    a_i(x)*a_i(x+e_i)=0 whenever x_i<=n_i-2.              (2)

Consider the count-grid directed graph on X with retained macroedges
x->x+e_i when a_i(x)=1. For fixed i, each count-grid line in direction i
is a path. Condition (2) says no two retained edges on that line are
adjacent. Different such lines are disjoint. Hence the retained macroedges
of one fixed class form a directed matching on X.

This is where count-invariance is essential: in a general cube graph one
order of two distinct same-class coordinates may survive while the other
fails. Count-invariance makes their retention identical and thus forces
both to fail.

## 4. Matrix conventions and the exponential estimate

Use real column vectors indexed by X. Define A_i by

    (A_i)_(y,x)=1  if y=x+e_i and that macroedge is retained,
                  0 otherwise.

Thus A_i sends a basis vector at the source to basis vectors at its targets,
and (A_i v)_y sums values from incoming sources. For positive weights z_i
with sum z_i=1, put

    A=sum_i z_i A_i.

For any real vector v, the matching property and2ab<=a^2+b^2 give

    2 v^T A_i v
      =2 sum_{retained i-macroedges x->y} v_x v_y
      <=sum_{retained i-macroedges x->y}(v_x^2+v_y^2)
      <=||v||_2^2.

Consequently

    v^T A v <= ||v||_2^2/2.                              (3)

This does not assert a bound on ||A|| itself. It is a bound on its symmetric
part, which is exactly what is needed for the exponential.

For v(t)=exp(tA)v(0), differentiate the squared Euclidean norm:

    d/dt ||v(t)||_2^2
      =2 v(t)^T A v(t) <= ||v(t)||_2^2.

Integrating gives

    ||exp(tA)||_(2->2)<=exp(t/2)  for every t>=0.          (4)

The count graph is graded by x_1+...+x_k; every edge increases this rank by1.
It is a finite DAG, and A^(N+1)=0. Thus exp(tA) is a finite polynomial here.
Let0 denote the all-zero count vector and n=(n_1,...,n_k) the terminal one.
An entry from0 to n can have only a walk of length exactly N. If W counts
the retained class words containing precisely n_i occurrences of each i,
then

    (A^N)_(n,0)=W product_i z_i^(n_i),
    (exp(tA))_(n,0)
      =t^N/N! * W product_i z_i^(n_i).                  (5)

There is no exponential-series tail to estimate: all other powers have
zero(n,0) entry. The absolute value of any matrix entry is at most the
Euclidean operator norm. Apply (4) to (5), then choose t=2N:

    W product_i z_i^(n_i) <= N!*exp(N)/(2N)^N.            (6)

## 5. Recover labelled cube paths

For a fixed class word, the n_i distinct coordinates of C_i may be assigned
to its n_i positions in any order. Count-invariance ensures all these
assignments are valid whenever the class word is valid. The choices are
independent across classes. Therefore

    P(G)=W product_i n_i!.

Choose z_i=n_i/N, which is positive and sums to1. Substituting in (6) and
cancelling the factors N^N yields

    P(G)/N! <= 2^(-N) product_i [exp(n_i)*n_i!/n_i^(n_i)].

This proves the first inequality in (1), including its exact finite factors.

For an integer r>=1, monotonicity of log gives

    log(r!) <= integral_1^r log(x) dx+log(r)
             =r log(r)-r+1+log(r).

Hence exp(r)*r!/r^r<=e*r. Multiplying this inequality proves the second
bound in (1). AM-GM gives product_i n_i<=(N/k)^k, proving the final bound.

## 6. The sublinear-class consequence

Consider any sequence of count-invariant square-free graphs in dimensions
N tending to infinity. The partition and the entire edge rule may vary with
N. Let k_N count their nonempty classes and assume k_N/N tends to zero.
Taking Nth roots in (1) gives

    [P(G_N)/N! ]^(1/N)
      <=(1/2) exp[(k_N/N)(1+log(N/k_N))].                (7)

Writing x_N=k_N/N, the extra exponent is x_N(1-log x_N), which tends to
zero. Therefore

    limsup_N [P(G_N)/N! ]^(1/N) <=1/2.                   (8)

This includes every fixed number of classes and every sublinear number,
without a bounded-memory or periodicity hypothesis on the count rule.

For a different starting vertex of the same invariant cube graph, split
each original class into coordinates initially zero and initially one.
After complementing the latter coordinates to orient that antipodal path
upward, the rule is count-invariant on at most2k_N classes. Thus the same
half-rate consequence holds uniformly over antipodal starting pairs when
k_N=o(N).

## 7. Sharpness within the class model

For N=2r, partition the coordinates into two classes of size r. At even
rank retain only edges adding a coordinate of the first class; at odd rank
retain only edges adding one from the second class. On every two-face,
either neither order survives or just one does, so the graph is square-free.

The only possible class word is alternating, while each class can be
internally ordered arbitrarily. Thus

    P(G)=(r!)^2,
    P(G)/(2r)!=1/binom(2r,r).

Its(2r)th-root limit is1/2, so (8) is asymptotically sharp for this class of
models. This sharpness example is elementary and is not presented as new.

## 8. What the theorem does and does not imply for the unrestricted route

The theorem rules out a geodesic-rate counterexample above1/2 from any
count-invariant family with sublinearly many exchangeable coordinate roles.
If an unrestricted maximum-antipodal-pair construction has rate>1/2, it must
evade this model, for example by requiring linearly many inequivalent roles.
This is a restriction on a construction strategy, not evidence that the
unrestricted maximum rate really exceeds1/2.

There is no established reduction from an arbitrary square-free cube graph
to such a count-invariant graph while preserving its antipodal path count.
Taking the union over coordinate symmetries can create squares. Taking an
intersection preserves square-freeness but can destroy the retained paths.

An approximation in ordinary global edge-edit distance is insufficient
by itself. For example, deleting all retained edges incident to one chosen
root destroys every geodesic from that root, while changing at most N edges
out of N*2^(N-1) ambient cube edges. A tiny global edit fraction can therefore
be a complete relative error for one chosen antipodal pair.

To transfer an exponential half-rate bound through an approximation, a
useful missing statement would need control on the retained-path measure
itself, such as a subexponential multiplicative loss, or a one-sided
square-free domination. Neither is supplied by this theorem.

For comparison, if starts and coordinate orders are both uniformly random,
every individual step uses a uniformly random ambient cube edge. If two
graphs differ on a fraction delta of ambient edges, a union bound gives
an absolute difference at most N*delta in their averaged full-geodesic
survival probabilities. That is a genuine distinction from a fixed root,
but an absolute o(1) error still does not preserve an exponentially small
half-rate quantity. This observation does not establish a reduction from
edge density to the maximum-pair bound.
