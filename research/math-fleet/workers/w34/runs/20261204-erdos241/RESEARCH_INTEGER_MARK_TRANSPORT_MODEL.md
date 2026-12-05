# Integer three-to-one transport with uniform averaging of colored outputs

Worker w34, Erdős 241. This is an integral countermodel to a particular proposed implication. It realizes the combinatorial transport and arbitrary bounded label tests on an ordinary integer interval. The labels in the construction are displacements; there is no assertion that the output is a three-term sum of assigned spatial labels or that these form a B3 set. Thus it isolates what a contradiction from the original B3 masks must use beyond the transport and local averaging statements alone.

## What is realized

There are intervals E=[0,N−1] and maps T:E→E along a sequence M→∞ with N asymptotic to M³ having all these properties:

* Each occupied target has exactly three sources, and the set of occupied targets has cardinality N/3.
* Every source carries the integer color h(n)=T(n)−n with |h(n)|≤M+o(M). Consequently there are O(M) distinct possible small shifts. Each color occurs at most C N/M times, with an absolute C. The three sources of a target have distinct colors.
* Mark n by its distinguished own color and the unordered pair of colors of the other two sources of T(n). Every product of three bounded color functions tested in these roles (symmetrize the last two, as needed) has a constant profile, depending on the functions and M. After this constant is subtracted on E, its normalized autocorrelations tend uniformly to zero at EVERY nonzero integer shift. This holds simultaneously over all three functions of modulus at most one, including choices made after the map is known. The same conclusion holds for pure target marks: zero off the target set, and a symmetrized product of the three incoming colors on that set. It includes the target indicator.
* Hence, for any complex averaging kernels κ with bounded ℓ¹ norm and ℓ² norm tending to zero, the normalized squared ℓ² norm of the convolution of any centered marked sequence with κ tends to zero, uniformly over the tests. Yet shifting each source by the displacement selected by its own color produces exactly the target measure 3 times its indicator.

The constant profile may equivalently be the sample mean over E. Outside E the centered arrays are zero. The statement measures absolute sums divided by N, including for shifts whose overlap interval is shorter.

## A bounded-displacement permutation with local counting formulas

Choose positive integers a,Q→∞ with b=a(2Q+1) a multiple of 3, and M=b(2Q+1). Choose N to be a multiple of 3b asymptotic to M³ and set L=N/b. Divide E into consecutive cells k=0,…,L−1 of b sites. Prescribe a balanced count A_kl of permutation edges from cell k to l. Away from the endpoints it is a for each l=k−Q,…,k+Q and zero elsewhere. At the endpoints fold the same symmetric walk by reflection: on a cycle of 2L cells let π map the representatives j<L to j and j≥L to 2L−1−j, and put

    A_kl = a · #{δ∈[−Q,Q] ∩ ℤ : π(k+δ mod 2L)=l}.

The matrix is symmetric: the direct lift uses a symmetric increment and the reflected lift has displacement −1−k−l modulo 2L. Every row and column sums to b, each nonzero entry belongs to {a,2a} for L≫Q, and all allowed displacements of sites are smaller than (Q+1)b.

Independently in each source cell, uniformly partition the sites into labeled outgoing slots with target-cell counts A_kl. Independently in each destination cell, uniformly permute its b incoming slots onto the actual target sites. Equivalently fix all suitably tagged slots first and use independent uniform b-permutations at each source and destination cell. This makes a genuine permutation P of E. For site i in k and site j in l set q(i,j)=A_kl/b². This symmetric probability kernel has max entry ≤2/M.

For any fixed s and a prescribed system of s edges (i_e,j_e) with all starts distinct, all ends distinct, all allowed, the joint probability is

    ∏_(k,l) (A_kl)_[ν_kl] / [∏_k (b)_[ν_k] ∏_l (b)_[ν'_l]]
       = (1+O_s(1/a)) ∏_e q(i_e,j_e).                                     (1)

Here [k] denotes falling factorial order, the ν_kl count the edges of each cell pair, and ν_k,ν'_l are their row and column sums. Uniform allocation without replacement gives the source factor and uniform destination permutations give the second denominator. The estimate follows by comparing each falling factorial with its fixed power. In particular it applies equally to a small collection of forward and inverse questions, once all edges are written with their prescribed orientation.

## Exact integer coalescence

Take independent copies τ,σ of this permutation. Partition the intermediate sites into groups (t,t+1,t+2) with 3|t. If τ(n) is in the group anchored at t, set T(n)=σ(t). Since both maps are bijective, every target σ(t), 3|t, has exactly three preimages, and no other point has a preimage. Every displacement has modulus at most 2(Q+1)b+2=M+O(b). Conditional on τ, the probability of any specified value h(n)=d is at most 2/M by the single-edge kernel for σ. The bounded-differences argument below makes this simultaneous in counts for all d.

## Approximate independence of different source rows

For a fixed n the following independent-draw experiment approximates its full color tuple up to O(1/a+1/M) in total variation. Sample i₀ with law q(n,·), let t be its anchor and let i₁,i₂ be the other sites of the group, in increasing order. Conditional on these, sample n₁,n₂,y independently with respective laws q(i₁,·),q(i₂,·),q(t,·). Record (y−n,y−n₁,y−n₂). Indeed in the actual model the specified τ edges are (n,i₀),(n₁,i₁),(n₂,i₂) and the σ edge is (t,y). In the independent experiment the collisions among n,n₁,n₂ have probability O(1/M). On collision-free outcomes equation (1) gives relative error O(1/a), uniformly. Thus the total variation estimate follows without conditioning on any rare prescribed value.

For distinct fixed n,n′ use two independent versions of this experiment. The chance that the two sampled group anchors coincide is O(1/M), since each initial slot has maximal point probability 2/M and each group has three slots. Collisions among the six proposed τ inputs, or the two proposed σ outputs, also cost O(1/M), counting n,n′ as distinct fixed sites. Conditional on the chosen initial slots the remaining draws are independent with maximal mass 2/M. Off these exceptional outcomes all prescribed edges are compatible, and (1) applies separately to τ and σ. The actual two-row joint law is therefore within O(1/a+1/M) of the product experiment. In particular there is no large correlation from the possibility that two rows meet the same target.

For sources farther than 10M from the endpoints, each kernel q used here is uniform on the sites of a contiguous window of M integers consisting of whole cells. It differs in total variation by O(b/M) from a homogeneous uniform increment of length M centered at its source, with either fixed rounding convention. Making these replacements in the one-row experiment costs O(1/Q). In the homogeneous experiment, translating n by a multiple of three translates the entire construction. For a shift of n by one or two sites, couple the original and shifted initial slot i₀ to be identical, at cost O(1/M). This keeps the anchor and its two other slots identical. Couple all three subsequent draws to be translates by that same one or two sites, again at cost O(1/M) for each uniform window. The resulting color tuples agree. The homogeneous mark law thus has a reference distribution, depending on M, within O(1/M) of its law at every source residue. This argument also preserves the order in which the other two slots are listed.

In consequence the one-row mean of any test of modulus at most one is within O(1/a+1/Q) of a fixed reference mean at every interior row. The two-row expectation of the product of the centered test and its conjugate is O(1/a+1/Q) uniformly at distinct interior rows. The O(M) boundary rows contribute O(M/N) to any normalized integer-lag average.

For a pure target test run the same argument in reverse. Given y first draw the inverse anchor candidate t with law q(y,·). If t is not divisible by three set the mark to zero. Otherwise draw the three inverse τ sites with the laws q(t+i,·), i=0,1,2, and use the colors y−n_i. For two distinct target rows, coincident candidate anchors and distinct groups whose needed inverse sites collide have total probability O(1/M) in the independent experiments. Formula (1) again controls all compatible outcomes. The spatial homogeneity argument couples the candidate t to stay fixed under a bounded shift of y, then translates the three inverse draws along with y. This proves the same single-row and two-row assertions for the pure marks.

## Simultaneity over every color choice and shift

Changing any one constituent b-permutation of τ or σ by a transposition changes at most two images of that permutation of E. At most two groups, hence at most six source marks, can change. The analogous target change affects only a bounded number of target marks. A normalized mean, a frequency count divided by N, or a normalized autocorrelation at any fixed integer lag therefore changes by at most C/N. Constants used for centering are reference expectations and are held fixed here.

Exposing the entries of the O(N/b) independent uniform b-permutations takes O(N) steps. Two possible values at any exposure can be coupled by a single transposition in the remaining completed permutation. The martingale bounded-differences inequality therefore gives tails at most C exp(−c N ε²) for deviations exceeding ε in a real or imaginary part of the indicated statistics. For individual color counts take ε=C'/M; the resulting exponent N/M² is of order M, sufficient to take a union over O(M) colors and obtain the claimed maximum frequency.

For products of three arbitrary bounded color functions, select a net of the unit disk at accuracy δ=M^(−1/8) independently for each value of each function on the O(M) available colors. This has size exp(O(M log M)). The product tests, their reference means and their autocorrelations change by O(δ) under such approximation. Concentration with tolerance δ and a union bound over this net and the at most 2N−1 relevant lags succeeds with probability tending to one. Include the sample means in the union; replacing reference means by these sample means costs o(1) in every normalized correlation. Thus deterministic maps with all the stated simultaneous properties exist. For each centered test C the zero-lag bound ||C||²/N=O(1) and the uniform o(1) off-diagonal bound give

    ||C*κ||²/N ≤ O(1)||κ||₂²+o(1)||κ||₁².

This integral model has an ordinary integer displacement direction, exact three-to-one image and asymptotically negligible same-target pair correlations at distinct source points. Its colors are not fixed spatial labels generating the original arithmetic sums. In particular no identity tying each occupied target to a sum of three fixed label positions is imposed. That omitted identity remains an essential possible source of an obstruction in the B3 problem.
