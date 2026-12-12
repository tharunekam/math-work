# Ordered slope realization and Laman sparsity of diameter-interval pure cuts

2026-12-12 UTC, w57 generation 4. Written mathematical theorem, not a complete Lean proof or independent review. Inputs: ORDERED-DIAMETER-INTERVALS.md and the original-coordinate full-cardinality minimal P-core strict cross-slack obstruction (PURE-CUT-DIAMETER-STRADDLE.md). The argument below is independent of the weighted residual threshold and of pairwise angle-order compatibility. It is a simultaneous deformation obstruction.

## 1. A positive-orthant exclusion for coherent cuts

Let there be r nontrivial pure cuts with mutually disjoint crossing unit-edge sets. For each cut j, orient its membership function chi_j so that all crossing diameter vectors, from 0 to 1, have positive projection on a common unit n. Let m complete an orthonormal frame. Orient all k diameter chords in the union of their crossing sets by positive n-projection, write their vectors as w_i=x_i n+y_i m with x_i>0, and let I_j be the indices of chords crossing cut j. For a shared chord every crossing membership difference in this orientation is +1. Every oriented crossing unit contact for cut j is the same unit vector u_j. As in ORDERED-DIAMETER-INTERVALS.md, u_j dot n>0. Set alpha_j=(u_j dot m)/(u_j dot n), T_j=m-alpha_j n.

For any amplitude vector c in R^r define two linear maps to R^k by
    F(c)_i = sum_{j:i in I_j} c_j,
    G(c)_i = sum_{j:i in I_j} alpha_j c_j.
Then
    { c : F(c)=0 and G(c)>=0 coordinatewise } = {0}.       (1)

Proof. Suppose c nonzero satisfies those conditions. Discard cuts with c_j=0 and form the membership-cell partition using the remaining cuts. Translate each cell by
    z(t)=sum_{j:c_j!=0} chi_j [ t c_j T_j - t^2 (c_j^2/4) n ].
A crossing unit edge crosses exactly one selected cut j, so its linear variation is zero and its squared-length variation has strictly positive quadratic coefficient
    c_j^2 (1+alpha_j^2) - (c_j^2/2)(u_j dot n) >= c_j^2/2.
All higher terms are harmless for sufficiently small t>0. For a diameter chord crossing any selected cut, orient it by positive n-projection. Its exact relative displacement is
    t F(c)_i m - [t G(c)_i + t^2 sum_{j:i in I_j} c_j^2/4] n
    = -s_i(t) n,
where s_i(t)>0 and tends to zero. Its exact squared-length change is s_i(t)(s_i(t)-2x_i)<0 for small t. There are finitely many pairs, so all cross-cell active pairs acquire strict slack simultaneously. Inactive cross-cell pairs keep their strict slack. This contradicts the minimal-core strict-slack principle. Thus (1).

In particular G restricted to ker F is injective, and its image L intersects the nonnegative orthant only at zero. This remains valid for every subfamily, with no assumption that I_j are intervals.

## 2. A common strictly ordered slope realization

There is a vector mu in R^k with every mu_i>0 annihilating L. Here is a direct finite-dimensional proof. The compact convex simplex Delta={z>=0:sum z_i=1} is disjoint from L by (1). Orthogonally project Delta onto L-perp and choose its point mu closest to the origin. It is nonzero. Convexity gives mu dot proj(e_i)>=|mu|^2>0 for each coordinate vector e_i. Since mu is perpendicular to L, this says mu_i>0. This proof includes the case L={0}.

The linear functional mu^T G annihilates ker F, hence factors through F and extends from range F to a linear functional nu^T on R^k. Therefore every cut satisfies
    alpha_j sum_{i in I_j} mu_i = sum_{i in I_j} nu_i.      (2)
Neither mu nor nu is asserted to be the true diameter stress. In particular nu_i/mu_i need not equal the original diameter slope y_i/x_i. This is a weaker but residual-free necessary condition.

Now suppose all I_j are nonempty contiguous intervals [l_j,r_j) in a common ordered list of chord indices 0,...,k-1. Define cumulative coordinates at the k+1 gap indices by
    X_b=sum_{0<=i<b} mu_i,
    Y_b=sum_{0<=i<b} nu_i.
Then X_0<X_1<...<X_k and
    Y_{r_j}-Y_{l_j} = alpha_j (X_{r_j}-X_{l_j})          (3)
for EVERY cut j. Thus the entire slope data must admit a single realization as segment slopes between strictly horizontally ordered gap vertices. A failure of this finite linear feasibility system certifies a forbidden deformation by the proof of (1) and the positive-orthant alternative. This does not require all chord residuals to be good.

## 3. The interval-endpoint graph is (2,3)-sparse

Construct the undirected graph whose vertices are gap indices and whose edge for cut j joins l_j and r_j. All edges are nonloops. Parallel edges are already excluded by duplicate-incidence obstruction; the proof below also excludes them.

For any nonempty selected subfamily with s cuts, v incident gap vertices and c connected components, we claim
    s <= 2v-3c.                                          (4)

It is enough to prove the connected case separately on each edge-component. In a connected subfamily, the interval indicator matrix F has rank v-1: the injective discrete-difference map d:R^k -> R^{k+1}, d(z)=(z_0,z_1-z_0,...,z_{k-1}-z_{k-2},-z_{k-1}), sends each interval indicator to the ordinary oriented incidence column e_l-e_r. The incidence columns of a connected graph on v incident vertices span the v-1 dimensional zero-sum subspace there. This follows, for example, by telescoping along paths from a fixed vertex.

We have G=F diag(alpha), so L=G(ker F) is a subspace of range F. By (1), dim L=s-(v-1), and it is a proper subspace of range F: the positive vector mu from Section 2 annihilates L but has positive dot product with every nonempty interval indicator. Therefore dim L<=v-2, giving s<=2v-3. Apply this argument to each edge-component; it is valid even when intervals of different graph components overlap in the chord list, because the argument concerns the selected subfamily alone. Summing gives (4).

Equivalently every nonempty subgraph of the interval-endpoint graph on v incident vertices has at most 2v-3 edges (the stronger componentwise bound holds). This is precisely the ordinary (2,3)-sparsity condition familiar from Laman's theorem, obtained here by an explicit geometric deformation. No graph rigidity theorem is needed.

A further consequence: if a connected subgraph has exactly 2v-3 cuts, its ordered slope realization on its incident gap vertices is unique up to translations and a common positive scaling. To see this, the transpose of the linear system Y_r-Y_l-alpha_j(X_r-X_l)=0 has columns consisting of incidence columns in the Y block and -alpha_j times those columns in the X block. The map c -> (F c,G c) is injective by (1); the difference map preserves injectivity. Thus the linear equations have full row rank 2v-3 on 2v variables. Their solution space has dimension 3. Two independent translations and the nontranslation realization from (3) span this space. A realization with increasing X differs from it by positive scale and translation. Hence tight subgraphs can be tested by exact linear algebra with no free positive-gap search.

## 4. Explicit finite pattern missed by pairwise monotonicity

Use six ordered diameter slopes h_i=i, i=0,...,5. Take all six intervals whose endpoints are in {0,2,4,6}: [0,2),[0,4),[0,6),[2,4),[2,6),[4,6). Give interval [l,r) its average slope (l+r-1)/2. Each cut slope is strictly between its smallest and largest original chord slopes, and all distinct coordinatewise ordered endpoints have strictly ordered slopes. Even the common ordered realization exists (mu_i=1, nu_i=i).

Nevertheless the K4 interval-endpoint graph has six edges on four vertices, exceeding (4)'s five-edge budget. The explicit amplitude vector in the displayed interval order is
    c=(1,-2,1,3,-2,1).
Direct substitution gives F(c)_i=G(c)_i=0 for every i. Section 1 constructs strict cross-cell slack by quadratic inward translations. This is an exact abstract counterexample to the sufficiency of the previous individual and pairwise angular tests, not an equal-diameter geometric optimizer. In fact ANY K4 in a qualifying coherent interval-endpoint graph is impossible, whatever its assigned slopes, by (4).

## 5. Scope

These new tests operate on interval-gap vertices, not the earlier original diameter-terminal graph; they capture a different rank dependency. They can be applied to a selected hemisphere-supported pairwise contact-disjoint family using the normal-cone construction of ORDERED-DIAMETER-INTERVALS.md. No theorem that the original positive-density nonunit matching yields a non-sparse gap graph is yet available. Nor is the off-core replacement gap resolved. The exact universal Erdős 99 statement remains open. This is a written conditional geometric theorem; no native Lean acceptance of it is claimed.
