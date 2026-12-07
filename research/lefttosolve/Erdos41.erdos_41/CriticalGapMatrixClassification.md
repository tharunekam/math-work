# Exactly which linear systems force colored site gaps to vanish

Fix h≥2. An ordinary integer B_h set has unique unordered h-sums including repetitions. Give e roles disjoint sets of sites A_j in one ordinary B_h set. A gap in role j is d_j=x_j−y_j, where x_j and y_j belong to A_j; zero is allowed. For a rational matrix M with e columns, ask for all coordinates that vanish in EVERY solution of Md=0 on EVERY such row. The following elimination computes the exact answer. It also characterizes every universally injective linear encoding (x_j)↦M x of the colored Cartesian product.

1. Start with the full set R of column indices.
2. Take the rational row span W_R of M restricted to those columns. If it contains a nonzero integer vector c with Σ|c_j|≤h, remove the entire support of c from R and repeat.
3. On termination all removed coordinates are universally zero. There is one ordinary B_h extension of any prescribed finite B_h prefix on which all surviving coordinates are nonzero simultaneously. All endpoint pairs of the surviving roles are site-disjoint, and all added sites can be placed beyond any prescribed threshold. Thus the final coordinate set is independent of choices in elimination.

If strictly positive gaps in all surviving roles are required, the same construction works exactly when the final rational kernel contains a strictly positive real vector. A nonempty relatively open positive cone contains a rational point outside the finite exceptional union used below. If some prescribed signs replace positivity, apply the corresponding sign changes of coordinates. Forced-zero coordinates may continue to use a singleton role.

## Reconstruction and converse realization

For necessity, a short integer relation Σc_j d_j=0 equates the sums of its heads and tails, reversing the orientations for negative c_j and repeating an edge |c_j| times. There are at most h terms on each side. Pad both sides by the same site to use B_h. On every role with c_j≠0, disjointness from all other roles then forces x_j=y_j. Previously removed roles contribute zero, so the next projected row relation is valid. This is the [short-circulation argument](ShortForestGapIndependence.md) on a matching with permitted zero gaps.

For the converse, suppose R is nonempty and the elimination has stopped. Every nonzero integral c on R with ℓ¹ norm ≤h defines a proper hyperplane on V=ker_Q(M|R): otherwise c would be in W_R. A finite union of proper rational hyperplanes cannot cover V. Take an integer vector u in V avoiding all those hyperplanes (choose a rational vector first and clear denominators). Each u_j is nonzero by taking a unit coordinate vector. Give the removed coordinates value zero. Then M u=0.

For a prefix containing negative integers, first translate it to the nonnegative integers, perform the construction there, and translate the completed row back. To realize u in the nonnegative case, take K>1+h max(A_old∪{0}), L>2h max_j |u_j|+1 and an integer b>h. For each role choose a distinct large power b^{m_j}. Its sites are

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


## Bounded multiplicity already implies injectivity

For any fixed rational M and h the following are equivalent: universal injectivity on the colored Cartesian product; a uniform finite bound on its maximum fiber size; and such a bound restricted to finite B_h rows with N sites of diameter at most C_h N^h and all colors of size at least N/(2e). The constant C_h in the last condition can be taken absolute for each order, independently of M and e. In fact every matrix with at least one residual coordinate has counterexamples of the last type, with a fiber of size ≥c_{M,h,old} N^{1/(2h−1)} on arbitrarily large rows after any fixed prefix.

Use the nonzero residual vector u from the converse proof. For n distinct parameters k choose a prime p>max(n,2h‖u‖∞,h), with p=O_{M,h}(n) for n large, and an integer radix B>2h‖u‖∞p of order O_{M,h}(n). Encode

    t_k = Σ_{j=1}^{2h−1} B^{j−1} [k^j]_p,

where residues lie in [0,p). Give each surviving role i the n sites K(T_i+u_i t_k), and each peeled role one site K T_i. Use K larger than all possible old partial sums and separate the role-count markers T_i by taking them equal to L times distinct high powers of h+1, as before, now with L>2h‖u‖∞ max t_k+1. Make all sites positive and above the old ones. The resulting maximum V is O_{M,h,old}(n^{2h−1}). Equal h-sums have equal count in each color and equal old partial sums. Let c_{ik} be the difference of the two counts of parameter k in surviving role i. Then Σ_k c_{ik}=0 and for each k, Σ_i |c_{ik}|≤h. The count markers leave Σ_k w_k t_k=0 with w_k=Σ_i c_{ik}u_i. The original two h-sums give Σ_k |w_k|≤2h‖u‖∞, so even signed digit coefficients cannot carry through B. The first 2h−1 power moments of the w_k therefore vanish modulo p; the constant moment vanishes by equal counts in each color. At most 2h different parameter values occur. The square Vandermonde matrix on those values, using exponents 0 through one less than their number, is invertible in F_p. Thus each integer w_k=0, since |w_k|≤h‖u‖∞<p. Short independence of u in its surviving coordinates now gives every c_{ik}=0. This proves ordinary B_h. The n synchronized tuples with common parameter k have identical output, since their vector is K(T+t_k u) and Mu=0. Their varying sites are all distinct, although forced singleton coordinates agree.

For completeness, the dense extension needs only the elementary power-sum graft. Choose a prime q>max(V,h), q≤2 max(V,h)+2. Keep the constructed witnesses and any old sites. For t∈F_q add one site with the h digits, from lowest to highest,

    (h+1)q + [t^h]_q,    [t^{h−1}]_q, ..., [t²]_q, [t]_q,

in base (h(h+1)+h+1)q. Old sites are nonnegative and <q. There are no carries in an h-sum; the low digit with k fresh terms belongs to [k(h+1)q,k(h+1)q+hq), determining k. When 1≤k≤h−1, the first k power sums among the higher digits determine all fresh summands by Newton's identities; when k=h the low digit gives the additional h-th power sum. The old equal-length multisets then agree. This is the same fresh-count mechanism as in the existing finite-prefix grafts. The new row has N≥q sites, diameter ≤C_h q^h≤C_h N^h and N=O_{M,h,old}(n^{2h−1}). The added q sites can be distributed among the colors so each color has size ≥N/(2e) for all large n; q dominates the O_{e,old}(n) old and witness sites (the radix may always be chosen so V grows faster than n). The n synchronized tuples remain, as claimed. This conclusion concerns endpoint diameter. Their early prefixes need not satisfy a uniform rank-by-rank upper bound.

[The rational verifier](verify_critical_gap_matrices.py) checks two elimination orders and builds an actual B_h extension with all residual coordinates nonzero, then tests every h-sum in the extension. It checks the rank-critical structural conditions and includes an explicit example with no scalar decoder in any of six roles. [The native receipt](receipts/critical-gap-matrices.json) gives counts and that example's exact matrix and kernel vector.

The forward finite elimination certificate is [CriticalGapMatrix.lean](CriticalGapMatrix.lean). Its [pinned kernel receipt](receipts/critical-gap-matrix-kernel.json) audits the short signed row and every successive elimination step. The construction and continuum proofs in this note are mathematical proofs. The [uncolored theorem](SharpUncoloredLinearPacking.md) gives exact maximal fiber sizes with arbitrary overlaps between role pools.
