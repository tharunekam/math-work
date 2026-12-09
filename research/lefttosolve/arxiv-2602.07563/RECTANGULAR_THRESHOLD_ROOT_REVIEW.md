# Root review of the full-disk threshold chain

## Scope and result

I independently read the full arguments in the eight manuscript versions recorded in
RECTANGULAR_THRESHOLD_REPLAY.json, together with their previously checked finite-log,
reverse-count and common-window prerequisites. I found no claim-breaking gap in those
versions. The strongest uniform conclusion is an absolute existence constant C with

    m >= n >= k >= 2,
    m >= C k log(2k)^2 log(2 log(2k))

implying nonvanishing of the original, unconditioned exponential matching transform
throughout its full normalized open unit disk. The shorter-side parameter may equal k,
and the statement is symmetric after transposition. There is also a linear sufficient
long dimension when the shorter-side aspect ratio lies in a fixed compact subset of
(1,infinity).

These are ordinary mathematical proofs. Their constants are not numerically specified.
The exact program checks below support algebraic identities; they do not replace the
analytic estimates, a Lean proof, or official catalog acceptance. In particular these
results do not settle square boards or all dimensions comparable to k.

## Stage construction and Gaussian response

The logarithmic-stage construction has no hidden complex inverse of 1+G: its analytic
approximants use the finite Neumann sum for 1+G Delta. The only rational denominators in
g and G on the complex stage neighborhood stay away from zero. Writing f(z)=z h(log z)
gives the stated relative Cauchy estimate along the analytic predecessor shift. The
reserved C0/J width keeps this shift inside the larger domain. The damping exponent
in the pole-dominated case retains d(b+d)>=b+1. Its lower bound is sufficient precisely
because 2 alpha > 3p+8nu; the other two dominant-denominator cases give stronger bounds.

For the degree-dependent windows J_d, the lower-order domains remain available at both
j and j-1 whenever j>J_d. The attenuation factors obey xi_(j,l)<=xi_(j,d) for l<=d,
so the weighted forcing comparison remains valid through partly completed windows.
Choosing the total strip cost first, and then D/N, leaves enough decay after restoring
the weights. On the remaining stage-degree pairs, the response kernel bounds the
whole past forcing of lower degrees, which is the quantity needed in the finite-log
induction. It is not an estimate of just a single transition.

The surplus-sensitive Gaussian argument correctly preserves the factor beta in a'(s).
The transition to the power tail occurs at H/beta. Keeping the accumulated
exp(-c d/beta) factor controls the remote tail even at small beta and the first relevant
degrees. The early-stage estimate and the fixed-positive-beta estimate close the
other cases. The resulting uniform four-thirds consequence uses overlapping surplus
regions; there is no uncovered boundary.

## Straightening the full finite row

The regular approximate equation has a residual with an outer G factor. Cancelling
this factor before estimating the apparent d/g singularity is essential and is valid
as an analytic identity. The change of variable xi=t exp(sum X_d t^d/d) gives exactly
D_t=(1+X)D_xi. The two derivative terms in the physical row use the same factor, so the
transformed row is exact through degree j.

The old degree-j coefficient cancels with its factor 1-j/j. This is why the actual
finite row can be used without inventing an old coefficient. In the coefficient-sum
norm, the off-diagonal change caused by the stage chart is O(r l/j); taking a fixed
small mark radius r absorbs it into the physical diagonal loss. Upper triangularity
preserves the incoming degree lower bound. During the first relaxation window, low
modes are suppressed relative to their (CJ)^l coefficient bounds and high modes are
suppressed relative to the entire exp(CrJ) incoming norm. The subsequent approximate
constant-mode error sums to o(1), and taking the finite logarithm and composing back
are valid in the retained fixed disk.

For the improved surplus range, D and N remain fixed multiples of log(2k).
Choosing Q=C_Q log(2k) log(2 log(2k)) after those constants makes the total strip cost
small. Choosing the surplus constant afterward keeps J below k/4. The narrower pole
cap ensures J|1-u|=O(b+1), while J/(b+1)>=Q still dominates log J. These are exactly
the two uses of Q in the mode-attenuation proof. The complementary pole region is
covered by the original finite-log response.

## Exact endpoint selections and connected expansion

Integrating the independent V lifetimes before the independent U spacings gives the
selection polynomial with its actual endpoint choices. The normalization z0 and the
off-diagonal endpoint increments are retained. Both row and column absolute activity
sums are O(tau), where tau=k/m. Conditional insertion of an endpoint multiplies its
moment by the stated product of D_e(p_e), so summing all insertion orders and dividing
by l! gives the full absolute coefficient bound.

For fixed nonsaturated aspect ratio, each conditional prefix product is bounded and
its tail decays faster than 1/j once e is a large multiple of K+p0. The complex
denominator bounds hold for every real background h>=0, not only integer counts.
This justifies the repeated integral formula for Boolean finite differences. The
exact moment splits into singleton moments and hyperedge factors before taking
absolute values. Connectivity requires the sum of edge-size-minus-one to be at least
l-1; the positive reweighting argument then bounds all connected hypergraphs, not
merely trees.

The auxiliary hard-core partition agrees with the true selection polynomial through
the chosen order because each hypergraph splits uniquely into its connected components.
Deletion gives its lower bound on the radius-two mark disk. The maximum principle
bounds the remaining analytic tail at mark one. Choosing tau small enough makes the
tail smaller than that lower bound; bounded K uses the elementary absolute estimate.

The uniform rescaling retains tau<=1-beta, which supplies the harmonic tail even
as beta tends to one. Its apparent slope loss sums to a constant by
x log(1/x)<=1/e, with x=|1-u|/beta^2. K*=beta K absorbs the interaction cost, and the
absolute insertion growth has exactly the required h K* scale.

At small beta the sharper tail proof uses E=C0(K+p0)/sqrt(beta). The lower bound
Re X_e>=c beta e+p_e and the upper bound for |X_e+1|^2 follow uniformly past E.
Choosing beta_* small and C0 large yields |D_e|<=exp(-2/e), hence a summable
(E/j)^2 tail and total insertion mass O((K+p0)/sqrt(beta)). This gives
h=tau beta^(-3/2), with the same connected expansion. Its overlap with the enlarged
straightened range, and the previous positive-surplus bound for beta>=beta_*,
proves the final uniform log-squared times log-log threshold.

## Independent exact replay

The root replay ran check_linear_nonsaturated_selection.py using Python 3.12.16 and
SymPy 1.14.0, with exact Gaussian-rational arithmetic. It compared the endpoint
selection sum to a separately coded physical event-flow recurrence at 27 complex
arguments and checked nine first-pole endpoints. It explicitly enumerated 1,107
connected endpoint selections and checked 132 coefficients of the truncated disjoint
partition; in total 1,764 ordered endpoint selections were processed. Every assertion
passed, exit status zero. The physical recurrence is independently evaluated rather
than reconstructed from the selection coefficients.

The replay includes interior and nonreal unit-circle points, and several shorter-side
aspect ratios at ranks two through four. These finite checks exercise cancellation,
normalization, Boolean interactions and component decomposition. The all-rank
conclusion rests on the written proofs and the independent reviews, not on extending
this finite sample.

The unrestricted target remains IN_PROGRESS. No official_checked status, publication
intent, lease release or upstream acceptance is recorded from this milestone.
