# Dense infinite Sidon sets

The target is a single infinite Sidon set of natural numbers whose counting function dominates every power with exponent strictly below one half, up to a constant depending on the exponent. The formal statement is in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/39.lean).

## Current result

Lean 4.33.1 verifies one finite Sidon set of **742,200,785,480,940** positive integers realizing the prescribed quotas at all 124 dyadic scales from 0 to 123. The same set has at least $k_j$ elements in each half-open band $[491\cdot2^j,491\cdot2^{j+1})$. The bands are disjoint and their quotas sum to the entire set size, so every one of those counts is exact. The last band contains **208,701,085,205,325** elements. [End-to-end theorem](FiniteHorizon123.lean) · [Exact statement](HorizonRowsAssembly.lean) · [50-module kernel receipt](finite-124-kernel.json) · [Construction](lifted-horizon.md)

The proof joins the 72 early rows to the 52 lifted rows. Every positive difference in the latter exceeds the diameter of the former. Within either family a positive difference identifies the scale and its ordered endpoints. The dyadic encoder then supplies the Sidon property for all unordered sums, including doubles. [Early rows](Prefix72.lean) · [Lifted rows](LiftedRows.lean) · [Finite encoding](FiniteRowsAssembly.lean)

The same 124-band prefix extends to an infinite Sidon set. Membership agrees with the finite set at every integer below $491\cdot2^{124}$. For arbitrarily large primes $p$, the infinite set contains at least $p$ integers below $4p^2$, giving the classical square-root ratio $1/2$ along unbounded cutoffs. The proof allows any prescribed finite Sidon prefix. [Joint theorem](PeakHorizon.lean) · [55-module kernel receipt](infinite-peaks-kernel.json) · [Construction and quantifiers](peak-extension.md)

A separate infinite example gives a lower bound at every cutoff. Its first $k$ marks all lie in $[1,k^3]$, giving at least $\lfloor X^{1/3}\rfloor$ marks through every positive integer $X$. Erdős 39 asks for one sequence reaching every exponent below $1/2$. That claim remains open. [Greedy construction](infinite-greedy.md) · [Kernel receipt](infinite-greedy-kernel.json)

The complete standalone Lean registry covers 72 modules and 196 selected declarations. The final joint import checked every declaration from verified public source closures. All checks used the stock Lean 4.33.1 kernel and its standard axioms. The earlier Mathlib-dependent assembly through scale 113 has a separate workflow. [Complete checker output and source hashes](full-core-kernel.json) · [Earlier 65-module clean build](clean-core-65-kernel.json)

## All-scale criteria and necessary bounds

Lean proves that if an interval of $t^4$ integers contains at least $t^2-t$ marks for $t\ge2$, every interval of diameter $t^5$ contains at most $11t^2$ marks. If this happens for arbitrarily large $t$, the Sidon set fails every eventual lower bound at exponent $4/9$. A joint two-interval inequality quantifies how distances used by one list of marks limit the density of a disjoint list elsewhere. [Infinite obstruction](DensePrefixScales.lean) · [Public verification](dense-prefix-kernel.json) · [Two-interval inequality](SharedWindowBudget.lean)

A near-maximal finite Sidon prefix can constrain later counts regardless of where new marks are placed. If an infinite set contains $\sqrt M-O(M^{1/4})$ marks in intervals of $M$ consecutive integers for unbounded $M$, its lower counting exponent is at most $2/5$. The paper proof counts which short differences the old marks have already used. [Dense-prefix obstruction](dense-prefix-obstruction.md)

The original conjecture is equivalent on paper to finite families on a preselected sparse sequence of dyadic scales. The number of previous blocks to compare can grow arbitrarily slowly. The cardinality loss must be uniform over all finite cutoffs. [Criterion and proof](sparse-anchor-criterion.md)

For blocks whose positive differences are all distinct, the lower limiting value of $\sqrt j\,|B_j|/2^{j/2}$ is at most $1/\sqrt{\log 2}$. At equality the block indices of represented differences follow an explicit logarithmic distribution in each residue class. Separating blocks by disjoint valuation levels is more restrictive; the lower counting exponent is at most $1/4$ even for irregularly spaced blocks, and at most $1/(3\sqrt{3})$ when the blocks are individually Sidon. The critical counting bound applies to the separated-block model and does not establish the registered lower bound. [Counting and residue law](critical-block-law.md) · [Valuation capacity](valuation-capacity.md)

## Working from the registered reduction

The sufficient hypothesis `Erdos39.erdos_39.R2.H1.R1.H1` asks for finite Sidon blocks in the intervals `[2^j, 2^(j+1))`. A block of size `k_j` must satisfy `2^j ≤ k_j^2 (j+2)^4`. Positive differences from different blocks must be distinct. The remaining steps of this route use the polynomial growth bound on the loss, a coding map for the dyadic labels and a compactness argument. See the [canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/1a2df0ad7cafa9b1c04c903310e3f1a9ddf0e6c1/reductions/Erdos39.erdos_39.R2.H1.R1.lean).

## Finite extension

Fix a finite set of forbidden positive differences from earlier blocks. In a single Sidon block each such difference occurs in at most one ordered pair. Remove the upper endpoint of each conflicting pair. The surviving set is Sidon and avoids all forbidden differences, at a cost of at most one point per realized forbidden difference. `DifferenceAvoidance.lean` formalizes the argument using the same `IsSidon` predicate as the catalog statement.

The remaining question is quantitative. When earlier blocks are close in scale, the union of their difference sets can be much larger than the number of candidate points. The deletion bound alone cannot supply blocks of the required size for arbitrarily large indices. The next estimates count realized collisions under modular dilation and test the size restrictions across several scales.

## Exact finite result

The family in `Finite113.lean` meets all four block conditions on scales 0 through 113. Its final block has 7,705,468,942,187 points. The independent integer replay checks the seed on its small relative coordinates and verifies the spacings, index capacities and prime certificates for the four subsequent bands. Run `python3 review_bands.py` and compare its JSON output with `band-review.json`. The finite Lean theorem and its axiom check await a pinned kernel replay. The explicit union already has the mixed-sum collision `1 + 131073 = 2 + 131072`. [Finite construction](band-rulers.md)

## All-scale rank transfer

For a strictly increasing positive Sidon sequence, allocate consecutive index runs to the prescribed block sizes. If the cumulative number of source marks through each dyadic endpoint covers all quotas assigned so far, translating each run into its own interval preserves its positive differences. Distinct runs therefore give blocks with disjoint positive differences. The conditional result is `Erdos39.RankTransfer.transfer_of_countThrough` in `RankTransfer.lean`. Its kernel replay is pending.

Applying the argument to Cilleruelo’s published infinite Sidon sequence gives block exponent `sqrt(2) - 1` in the asymptotic sense. The accompanying note supplies the quota choice and limiting argument. The registered block condition requires exponent one half with the specified polynomial factor, and the original Erdős 39 theorem remains open. [Rank-transfer argument](rank-transfer.md)


## One finite Sidon set

The bounded code maps the 114 explicit blocks into a single Sidon set. It contains 27,506,351,319,845 positive integers and its largest element is 4,683,451,957,576,667,716,005,519,575,971,422,135. The finite verifier computes every block cardinality and endpoint from its defining formula. It also checks all 459,361 unordered sums on a 958-point sample. [Finite coding argument](coded-horizon.md)

A single code for unbounded inputs has a scale expansion of $j^{1+o(1)}$. Applied to blocks meeting the fixed polynomial envelope at every scale, it gives an infinite Sidon set with at least $\sqrt N/(\log N)^{5/2+o(1)}$ marks through $N$. The all-scale block premise remains open. The arbitrary-envelope parent is equivalent on paper to the original conjecture. [Code and bounds](polynomial-code.md) · [Both implications](block-equivalence.md)

For a nested family of input spaces over one finite base field, infinitely many quadratic product spans have dimension at least $3n/2$ when the input dimension is $n$. This restricts the density attainable by reserving full independent coordinate boxes for the input and its square. [Finite-field analysis](quadratic-field-blocks.md)


The formal statements in `CodedFinite113.lean` give a single positive Sidon witness and a lower bound on its number of points in each of the 114 scaled intervals. For natural-number arithmetic this witness translates the centered code used in the finite endpoint calculation by 113. The cardinalities are identical. Kernel replay is pending.

For any uniform encoder on positive inputs below $2^L$, the pair consisting of the uncoded sum and the smaller dyadic label has exactly $L(2^L-1)$ possible values. In particular an integer, nondecreasing expansion envelope obeys $h(L-1)\ge L$ for $L\ge 2$. Together with the global construction, this pins down its optimal polynomial exponent. [Exact count and hypotheses](codec-lower-bound.md)

## Residue-restricted finite rulers

Using one prime ruler and restricting each block to indices whose quadratic residues fall in a common half gives the prescribed compatible blocks through scale 115. This extends the explicit 114-scale construction as an existence result. The count certificate is independent of a Lean kernel run. [Half-residue construction](half-ruler.md)

Restricting residues to thirds gives compatible blocks through scale 116. A parity split in the later blocks and a direct spacing estimate for earlier ranks gives them through scale 118. [Residue thirds](third-ruler.md) · [Parity construction](parity-horizon.md)

## Cyclic construction through scale 119

A cyclic Sidon ruler and an independent-set estimate extend the existence certificate to 120 scales. The blocks contain 198,303,818,030,881 marks in total. A bounded label code combines them into one finite Sidon set of that size. This proof chooses suitable cyclic intervals by averaging. The companion Python replay verifies all 48 window inequalities and primality. Its smallest margin is 410,456 marks at scale 72. At this stage the earlier Mathlib assembly covered scales through 113. The subsequent standalone proof reaches scale 123. [Construction and certificate](cyclic-horizon.md)

## Lean 4.33.1 core proofs

The pinned kernel checks the predecessor-window bound for sparse anchors, uniqueness of the alternating dyadic labels, and a capacity bound for disjoint binary branching levels. The binary theorem already rules out the modeled 29-scale configuration. The all-cutoff near-square-root construction remains open. [Sparse anchors](SparseAnchor.lean) · [Signed labels](SignedDyadicTags.lean) · [Binary capacity proof and verification](valuation-kernel.json)

Lean checks the 123 exact dyadic quotas, 30 cyclic supply bounds and their scale permutation, five square-root intervals, 23 short-window bounds, and 25 final supply bounds. The smallest spare supply in the final windows is 380,746,982,823 at scale 116. The quotas sum to 533,499,700,275,615. This checks the arithmetic component of the finite construction. [Arithmetic certificate](Arc122Arithmetic.lean) · [Combinatorial construction](arc-horizon.md)

The bounded dyadic code recovers the ordinary sum and both block labels at every finite horizon. The assembly theorem combines that decoder with uniqueness of positive within-block differences to prove that every encoded pair sum has a unique unordered representation. Lean also checks integer counts for disjoint binary valuation masks and injectivity of the bad-adjacency count at a fixed decrement in the shifted-arc construction. [Bounded decoder](BoundedDyadicCodec.lean) · [Sidon assembly](BoundedSidonAssembly.lean) · [Pinned decoder audit](NativeCodecAudit-receipt.json)

For every positive comparison budget tending to infinity, the pinned kernel checks the existence of sparse exponents with consecutive ratio tending to one, additive gaps tending to infinity, and a factor-three bound for every index outside the prescribed comparison window. On paper, a single cyclic Sidon set per cutoff suffices if suitable arcs at all requested scales each contain enough marks. The arc centers can be chosen independently. Constructing these sets uniformly remains open. [Verified scheduling theorem](SparseAnchorRatio.lean) · [Cyclic criterion and Fourier obstructions](cyclic-concentration.md)
