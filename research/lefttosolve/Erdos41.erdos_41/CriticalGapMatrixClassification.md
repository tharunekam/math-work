# Exactly which linear systems force colored site gaps to vanish

Fix h≥2. An ordinary integer B_h set has unique unordered h-sums including repetitions. Give e roles disjoint sets of sites A_j in one ordinary B_h set. A gap in role j is d_j=x_j−y_j, where x_j and y_j belong to A_j; zero is allowed. For a rational matrix M with e columns, ask for all coordinates that vanish in EVERY solution of Md=0 on EVERY such row. The following elimination computes the exact answer. It also characterizes every universally injective linear encoding (x_j)↦M x of the colored Cartesian product.

1. Start with the full set R of column indices.
2. Take the rational row span W_R of M restricted to those columns. If it contains a nonzero integer vector c with Σ|c_j|≤h, remove the entire support of c from R and repeat.
3. On termination all removed coordinates are universally zero. There is one ordinary B_h extension of any prescribed finite B_h prefix on which all surviving coordinates are nonzero simultaneously. All endpoint pairs of the surviving roles are site-disjoint, and all added sites can be placed beyond any prescribed threshold. Thus the final coordinate set is independent of choices in elimination.

If strictly positive gaps in all surviving roles are required, the same construction works exactly when the final rational kernel contains a strictly positive real vector. A nonempty relatively open positive cone contains a rational point outside the finite exceptional union used below. If some prescribed signs replace positivity, apply the corresponding sign changes of coordinates. Forced-zero coordinates may continue to use a singleton role.

## Reconstruction and converse realization

For necessity, a short integer relation Σc_j d_j=0 equates the sums of its heads and tails, reversing the orientations for negative c_j and repeating an edge |c_j| times. There are at most h terms on each side. Pad both sides by the same site to use B_h. On every role with c_j≠0, disjointness from all other roles then forces x_j=y_j. Previously removed roles contribute zero, so the next projected row relation is valid. This is the [short-circulation argument](ShortForestGapIndependence.md) on a matching with permitted zero gaps.

For the converse, suppose R is nonempty and the elimination has stopped. Every nonzero integral c on R with ℓ¹ norm ≤h defines a proper hyperplane on V=ker_Q(M|R): otherwise c would be in W_R. A finite union of proper rational hyperplanes cannot cover V. Take an integer vector u in V avoiding all those hyperplanes (choose a rational vector first and clear denominators). Each u_j is nonzero by taking a unit coordinate vector. Give the removed coordinates value zero. Then M u=0.

To realize u, take K>1+h max(A_old∪{0}), L>2h max_j |u_j|+1 and an integer b>h. For each role choose a distinct large power b^{m_j}. Its sites are

    K L b^{m_j}              and              K(L b^{m_j}+u_j).

When u_j=0 use the singleton. The exponents may be increased so all new sites are positive, beyond the prefix, and distinct across roles. A putative equality of h-sums first gives equal old partial sums modulo K; their values lie in [0,K), so they are equal as integers. Divide by K. The two offset sums differ by at most 2h max |u_j|, strictly below L, while the rest is a multiple of L. The two offsets and the two tag sums are therefore separately equal. Uniqueness of base-b digits determines the count of entries from each role. If c_j is the difference in usages of the second site of each nonzero role, these equal role counts imply Σ |c_j|≤h. Indeed |c_j| is at most that role's common count. Equality of the offset sums and the choice of u therefore give c=0. Both choices within every role now occur with the same multiplicities. The two old partial sums have equal lengths and equal values, hence equal multisets after padding. This proves B_h and supplies gaps d_j=K u_j.

The construction is finite and effective: take a rational basis v_1,…,v_m of V and try v_1+t v_2+⋯+t^{m−1}v_m at successive integer t. Every forbidden short form excludes only finitely many t. The number of possible short vectors at each deletion step is finite as well. This problem permits arbitrary gap magnitudes subject to M. [InverseGapRealizability.md](InverseGapRealizability.md) addresses a different input, prescribing actual gap values and allowing shared endpoints between their roles.

## The critical number of input roles

Let t=rank_Q M. Removing the support of a short row relation removes ≤h columns and decreases row rank by at least one (the projection of W_R has a nontrivial kernel). Thus universal injectivity implies e≤ht. In particular if e>ht some nonzero gap vector is always realizable.

When e=ht and the encoding is universally injective, every step of any complete elimination removes exactly h columns, its row rank drops by exactly one, and its nonzero coefficients are all ±1. Lift each detected vector back into the original row space. In the order the roles were removed, these t lifts form a row basis of the following shape:

* Row i vanishes on all blocks later than i.
* On its own new block of h roles, all entries are ±1.
* Earlier columns can have arbitrary rational entries.

Independence follows by inspecting the last nonzero row coefficient in a linear combination on its new block. Conversely such a triangular row basis recovers h colored sites, as an ordinary signed h-sum, at each step after subtracting known earlier contributions. This proves an iff classification at the scale e=h rank M. Every nontriangular critical matrix admits an explicit ordinary B_h counterexample, even after an arbitrary prefix. The result applies just as well to a system expressed in redundant output coordinates by passing to a rational row basis.

## Consequence for physical continuum tests

Assume M has t independent integer rows, e=ht, and is universally injective on colored B_h products. Let μ be a locally finite measure on the real line such that every signed convolution of h copies of μ has Lebesgue density bounded by one. It follows that the pushforward under M of the product of ANY e submeasures 0≤μ_j≤μ has Lebesgue density at most

    1 / covol(M ℤ^e)       on ℝ^t.                                        (1)

Here the output lattice is full rank. Work first with finite compact restrictions, then exhaust. Take an invertible rational P giving the triangular basis above. In row i of PM the contributions from its new h independent variables have signed convolution bounded by Lebesgue measure, translated by the earlier variables. Integrate a nonnegative test in the last h variables first; this bounds the last output coordinate by ordinary Lebesgue measure while retaining the previous variables. Iterating from last row to first bounds the pushforward for PM by t-dimensional Lebesgue measure. Undoing P multiplies this density bound by |det P|. Selecting one pivot column from each new block in PM gives a triangular integral-diagonal matrix of determinant ±1 (its other entries may be rational). Its columns generate a covolume-one sublattice of PM ℤ^e. Therefore |det P| covol(M ℤ^e)=covol(PM ℤ^e)≤1, which proves (1).

For a discrete colored B_h product each point of the lattice admits at most one representation, so the right side of (1) is exactly the ordinary normalized lattice packing upper after broad physical scaling. Thus all rank-critical finite linear packing tests of this type are already respected by a continuum object with the signed h-fold capacity. For h=3 the [critical signed convolution model](CriticalSignedConvolutionModel.md), after a common positive scalar reduction of its mass, has both the cubic growth and all required signed caps. The multivariate conclusion holds simultaneously in every finite number of output dimensions. Extra information such as actual lattice holes, shared coordinates between colors, nonuniform scaling across outputs, or nonlinear correlations is outside this implication.
