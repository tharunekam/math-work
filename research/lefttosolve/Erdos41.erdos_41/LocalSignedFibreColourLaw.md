# Nested signed-fibre colour law with exact overlap exceptions

Run w48-erdos41-20261204, root Erdos41.erdos_41. Written partial result, not a kernel receipt. No finite minimax computation is repeated.

## 1. A uniform two-record overlap bound

Let A be a finite B3 set of n distinct integers. A record is an integer coefficient vector of the form P-N where P,N are disjoint multisets of sites in A and |P|+|N|=3. Its type is |P| (0,1,2,3), and its value is the signed sum. Fix canonical slot order: positive sites in increasing order with multiplicity, then negative sites in increasing order. Within each type a value determines its record: move negative terms across an equality to obtain two triple sums, use B3, and cancel. The disjoint-support condition is important. B3 also implies B2 and B1 by padding.

**Lemma.** For every integer h and any two fixed types, there are at most 72 n^2 ordered pairs of DISTINCT records (R,S) sharing at least one site and satisfying value(R)-value(S)=h. The same estimate holds after restricting either record family arbitrarily, and h need not be small. A record with any repeated site is one of at most 3n^2 records of its type.

Proof. The repeated-site count follows by choosing a pair of equal slots (at most 3 choices) and two site values. For the overlap estimate, choose one of the at most nine pairs of slots witnessing a shared site x. In the difference equation remove these two slots. We first bound ordered assignments of four remaining signed slots with a fixed right side t. If the signs have at least three of one sign, fix one slot so the remaining three have the same sign. There are at most 6n assignments, by B3. If there are two of each sign, write u+v-w-z=t. For t != 0, fixing u leaves at most two assignments with v distinct from both w,z, by injectivity of reduced signed triples of type 1. If v equals w or z, the equation reduces to u-z=t or u-w=t. There is at most one ordered pair of distinct sites realizing the nonzero difference t, by B2. Each cancellation case therefore contributes at most n assignments, and the total is at most 4n. For t=0 the B2 bound is at most 2n^2 assignments.

If the chosen shared slots cancel in the difference equation, the residual target is h. For h=0 and two residual positive and two negative slots, B2 forces equality of the residual multisets, so the full formal signed records coincide, excluded by hypothesis. All other cases contribute at most 6n assignments per x. If the two shared slots instead reinforce in the difference equation, the residual target is h-2x or h+2x. The exceptional zero target can occur for at most one x for that pair of slots. For all other x there are at most 6n assignments, and for the exceptional x there are at most max(6n,2n^2) (the 6n bound still applies if the signs are not balanced). Thus the total is bounded by 6n^2+2n^2 per pair of slots, and at most 72n^2 overall. This counts ordered assignments even when the canonical order would exclude them, so it is an upper bound for the canonical records. No restriction on the integer size of h is used.

## 2. Exact joint law for translated local fibres

Fix k slots. Each slot specifies a type, an integer shift h_j and an arbitrary deterministic subfamily of records of that type. At each integer t, slot j is empty if no record in its subfamily has value t+h_j, otherwise it contains its unique record R_j(t). Let I be a nonempty finite integer interval of possible t. Treat repeated appearances of the SAME record in different slots as the same object, including identical appearances from overlapping rank windows. A position t is bad if some nonempty record repeats a site internally, or two distinct nonempty records share a site. The lemma yields the exact deterministic bound

    #bad <= (3k + 72 binom(k,2)) n^2.                       (1)

Indeed a record fixes t for its slot, and two records at slots i,j satisfy the fixed difference h_i-h_j. The bound is simultaneous across widely separated translations and across arbitrary subfamilies, including nested or overlapping rank windows.

Assign each site an independent uniform colour in {1,...,K}. Read the triple of colours in canonical slot order; empty slots carry an empty symbol. Define a deterministic reference probability law at t: condition on the actual occupancy and equality partition of records at that t, then attach independent triples of independent uniform colours to every distinct nonempty record, with identical records sharing one triple. The law has no assumption of independence of the underlying signed values or of the original row. At every good t, the true random colour vector has exactly this law, since every distinct used site is independent. At bad t the total variation distance is at most one. Hence the expected empirical distribution of vectors over I differs from the averaged reference law by at most

    (3k+72 binom(k,2)) n^2 / |I|.                          (2)

This comparison conditions on the exact deterministic occupancy and equality skeleton, not on a continuum approximation or a residue distribution.

## 3. One colouring works simultaneously for growing windows

Let A now be an infinite B3 row of nonnegative integers satisfying a_i <= D i^3 with D fixed but arbitrary. The following result holds conditionally on existence of such a row. Fix K>=2 and any constant C>=1. At each n use the first n sites and fix, before choosing the random colours, any dictionary of at most n^B record subfamilies for each type, with B fixed. For example the dictionary can contain all subfamilies defined by three canonical site-rank intervals (at most (n+1)^6), with any further polynomial-sized deterministic collection of restrictions. These dictionaries may differ with n and depend on the actual row, but not on the colours.

Use a single infinite iid K-colouring. Almost surely, for every sufficiently large n, simultaneously for:

* every integer interval I inside [-Cn^3,Cn^3] of length at least n^3/log n;
* every choice of k <= floor(log n/[4 log(1+K^3)]) slots with shifts in [-Cn^3,Cn^3], types and subfamilies from the dictionaries;

we have the following bound on total variation between the actual empirical colour vector distribution and the averaged reference law:

    TV <= n^(-1/8) + (3k+72 binom(k,2)) n^2/|I|.          (3)

In particular the discrepancy tends to zero uniformly. One may take all positive integral C simultaneously by a countable intersection. There is no need for a finite coefficient ceiling on D. The cap is used only to place all physical values of interest inside polynomial-length ranges; the finite inequalities themselves are cap-free.

Proof. For a fixed test, let E be any event in the finite alphabet of k-slot colour vectors, and let X_E be its empirical frequency over I. Recolouring a single site affects at most 3n^2 records in any one type: choose a slot occupied by the site and the other two sites. Thus it affects at most 3kn^2 base positions, and changes X_E by at most 3kn^2/|I|. McDiarmid's inequality on the n independent colours yields

    P(|X_E-E X_E| > u) <= 2 exp(-2u^2 |I|^2/(9 k^2 n^5)).

The vector alphabet has at most M=(1+K^3)^k symbols and at most 2^M events. At the stated k, M<=n^(1/4). The number of choices of intervals is O_C(n^6), and the number of slot sequences of length at most k is at most exp(O_{B,C,K}((log n)^2)). For u=n^(-1/8), the negative exponent is at least a positive constant times n^(3/4)/(log n)^4, using the minimum interval length and maximum k. Union bound over all events and tests gives a summable probability in n: the log of the prefactor is at most O(n^(1/4)+(log n)^2), dominated by the negative exponent. Borel-Cantelli then proves that empirical and expected empirical laws have TV at most u simultaneously for all tests for all sufficiently large n. Equation (2) and the triangle inequality prove (3). The single infinite colouring is the same for all n; independence between different n is not required. For k=0 the comparison is trivial.

## 4. Consequences and precise limitation

For fixed finite shifts, distinct record pairs in any signed layers with a prescribed physical displacement share sites only O(n^2) times, irrespective of the displacement. In particular, on a cubic-size physical interval almost all occupied short-defect pairs are primitive in the sense of having six distinct sites (after excluding repeated sites), even when the two records have different signs. Equation (3) also allows logarithmically many simultaneous translated fibres and arbitrary overlapping rank intervals. Conditional on their exact occupancy and identity pattern, the marks of distinct records asymptotically have the independent reference law on empirical tests, despite the global deterministic B3 incidence constraints. This is a stronger kind of local joint colour statement than separate one-record marginal balances. It uses no dilation, so it incurs no cost in the cubic coefficient.

It does NOT make the actual occupancy skeleton independent, change any integer sums, force overlap of distinct uncoloured records, or establish independent site markings conditional on an adaptively chosen colour-dependent skeleton. In particular the reference law retains the actual occupancy and identity partition at each base position. Its possible cross-scale incompatibility is exactly what remains to be proved; the colouring does not provide that incompatibility for free. No inference to zero normalized liminf or an infinite B3 construction is made. This is not an original-signature proof, and finite tests below are not a Lean verification. Potential overlap with remote LocalTripleFibre or other colour results must be audited once access is restored. The new direction is the uniform arbitrary-shift, all-sign overlap estimate and simultaneous growing-window conditional colour law; it is not a rerun of the mixed modular moments or coloured high-order basis results.

## 5. Audit

On Dec 7, 2026 UTC the official desk https://lefttosolve.com/p/Erdos41.erdos_41 listed the root open, two open top-level reduction hypotheses, and zero active root agents. Private STATE retrieval returned HTTP 403 rate limiting at 15:20:43 UTC, so no fresh worker inventory or receipt/CI verdict is inferred. Local Lean is absent. This written theorem and finite regression must be compared with the live notes before claiming historical novelty or publishing. No completed finite computation was repeated and no upstream submission or reassignment was made.

## 6. Application to adjacent defect palettes on every dyadic shell

The preceding law applies to an actual short-defect graph, not just unrestricted pairs. Let n be even, and take the shell of ranks n/2+1,...,n of a hypothetical a_i<=D i^3 B3 row. Write T for its positive triple records and sort their distinct values. There are binom(n/2+2,3)>=n^3/48 values, all in [0,3Dn^3]. Fix an integer H>=max(1,ceil(288D)). At most 3Dn^3/(H+1)<=n^3/96 of the adjacent gaps exceed H. Hence at least n^3/96-1 adjacent pairs have gap in {1,...,H}. For at least one d in this fixed palette there are >=(n^3/96-1)/H such pairs.

Use the dictionary of rank-window restrictions and apply (3) with H+1 slots (or just d+1 slots), all the positive triple type of that shell, shifts 0,1,...,d. Choose a fixed C>3D+H+1 and let I include the whole interval [0,ceil(3Dn^3)] inside [-Cn^3,Cn^3]. The event that slots 0,d are occupied and every intermediate slot is empty selects exactly the adjacent pairs of displacement d. Their two endpoint records are distinct. At every t selected by the reference law, the two endpoint colour triples are independent and uniform. Consequently, simultaneously for every d<=H and every prescribed ordered six-colour word w, the actual number of selected edges of word w differs from K^(-6) times the uncoloured count by o(n^3). The error is uniform in d,w and n; exceptions from shared or repeated sites are O_H(n^2) and can be discarded. Thus on every sufficiently late dyadic rank shell one common gap d<=H supports >= c(D,H,K)n^3 primitive edges of EACH prescribed six-colour word. This uses one colouring for all shells, with no height change. More generally the same argument applies to any bounded finite pattern of occupied and unoccupied signed-fibre slots and any fixed exact colour word on its distinct occupied records, with an additive o(n^3) discrepancy. The word ordering is the canonical within-sign ordering, not a claim about arbitrary reordered rank words.

The exponent n^2 in the overlap bound is optimal in general: for fixed distinct sites a,b, take any two-element multiset P from A\{a,b}. The distinct positive records P+{a} and P+{b} share P and have fixed displacement a-b, giving binom(n-1,2) ordered pairs. Thus an improvement to o(n^2) for arbitrary displacements would be false.

This corollary adds an exact local colour-mixing constraint on adaptive-in-position but colour-independent short-defect edges. It does not make the short gap d common to all shells, or constrain the gap counts of the uncoloured graph beyond the elementary counting argument. A finite palette pigeonhole gives a recurrent d but cannot force cancellation of equations with disjoint rank supports. The missing all-D incompatibility remains open.

## 7. Exact regression receipt and access retry

The accompanying `verify_local_signed_fibre_colour_law.py` completed successfully: 32 true B3 rows, 19,320,188 distinct shared-site record pairs across all sign-type pairs, 553,584 displacement cells, 960 translated and overlapping slot tests, 35,784 good base positions, 30,521 bad base positions, and 20,608 exhaustive binary colour assignments on good positions. The tests compare exact empirical assignment supports with independent reference word supports. They do not establish the infinite concentration argument by computation. The finite overlap count is checked on exact signed integer sums, not modular arithmetic.

A second STATE retrieval at 15:26:30 UTC and protected original-signature workflow 47813051856 at 15:26:55 UTC both returned HTTP 403 rate limiting. The official brief was also read, including existing checked reductions and continuum countermodel warnings. No remote commit or CI result is inferred. No Lean executable was present in this runtime.
