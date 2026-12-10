# Fixed-price optimal horizontal repairs have bounded conflict degree

Written mathematics; independent finite replay, not a Lean theorem or a proof of the root. Use the notation of priced_horizontal_deletion.md: m=n-1, K=2^m, crossing proposal T, conflict graph D=L[T], and z(T)=e_Z(V minus T). Set raw price mu=4 lambda/m. For each conflict, omit one horizontal copy. Let H(T,b) count newly empty horizontal faces under those deletion labels b. The cost to minimize is

    B(T,b)=K-|T|+|D|+mu(z(T)+H(T,b)).

## Local trimming: a dimension-independent degree bound

If u is selected and has d=d_D(u), remove u from T and restore the omitted horizontal copies for the d incident conflicts, retaining all other labels. This is a valid literal repair. The raw edge-cost term changes by 1-d. Horizontal vacancies cannot increase, since only horizontal edges are restored. The mixed vacancy increase is exactly c=|N_Z(u) minus T|: those and only those Z edges become newly uncovered. The L and Z site edges are disjoint, hence c<=m-d. Consequently

    B(T minus {u},restricted b)-B(T,b) <= 1-d+mu*c.

At every global minimizer within this repair class (not necessarily a global cube optimum), d-1<=mu*c<=mu(m-d). In particular

    d <= r=floor((1+mu*m)/(1+mu)) <= floor(1+4 lambda).

This holds equally for the optimum of any surrogate retaining an arbitrary subset of the nonnegative vulnerable-face penalties, or for the expectation under any deletion-label law fixed on all L before T is chosen: restricting a label assignment or its law to a smaller D can only remove active terms. Also it holds for additive nonnegative edge charges in place of H. The proof uses no asymptotic assumption. If equality d-1=mu*c holds and a smallest-cardinality minimizer is chosen, the local inequality is strict unless the bound on the cost change is strict in the wrong direction (which cannot occur); indeed removing u would otherwise attain a smaller minimizer. In particular if mu(m-2)<1, every minimizing D is a matching; at equality a smallest-cardinality minimizer has matching D. For mu=4 lambda/m, every lambda<=1/4 satisfies the strict inequality. At mu=0 a smallest-cardinality minimizer is independent.

## Exact and asymptotically exact removal of adjacent-charge terms

Let R(T,b) count only active vulnerable singleton and opposite-two-edge horizontal faces, with their exact label-dependent vacancy penalties; omit adjacent-two-edge and triple faces. Every omitted face that becomes empty contains at least one adjacent pair of projected conflict edges. A projected wedge at a site determines one geometric site square, and belongs to at most two horizontal layer faces. Charging each omitted face to any one such wedge gives, for every T,b,

    0 <= H(T,b)-R(T,b) <= 2 W(D),
    W(D)=sum_u choose(d_D(u),2).

If D has maximum degree at most r, then 2 W(D)<=2(r-1)|D|<=r(r-1)K. Let B_H and B_R denote the two optimum costs. The R-optimal mask satisfies the same local degree bound, because each retained active face penalty is nonnegative and monotone in the selected conflict subset with labels fixed. Extend its labels to the full repair cost. Thus

    0 <= B_H-B_R <= mu*r*(r-1)*K.

The normalized per-row gap divided by K is at most 4 lambda*r*(r-1)/m, tending to zero for every fixed finite lambda. For lambda<=1/4 the gap is exactly zero in every dimension. This is an exact small-price reduction of the arbitrary-label horizontal repair optimization to singleton and opposite-pair penalties, not just a quadratic small-price approximation. The reduction does not permit crossing-oriented omissions, and does not prove that the original row has any positive-gain repair.

For the fair independent axis-parity deletion law of priced_correlated_deletion.md the expected H is S/2+A/4 (S active singleton faces, A active adjacent pairs). Omit A/4, leaving a singleton-only linear capacity c_l=1+mu*(c_l^0+c_l^1)/2, where c_l^a counts horizontal singleton incidences in layer a. The resulting min cut has bounded conflict degree by local trimming. Since A<=2 W(D), the gap between the optimal expected cost and this single finite-capacity min-cut value is at most

    mu*r*(r-1)*K/4.

Again it is exactly zero for lambda<=1/4, and o(K) for any fixed lambda as m grows. The same argument applies to each fixed deterministic axis-parity phase (with its own singleton capacities and the larger bound mu*r*(r-1)*K). Thus the previous uniform allocated-charge obstruction for D=L is irrelevant to the optimizer of this low-price relaxation; even for fixed arbitrary price it is the actual conflict degree, not the ambient incidence load, that controls the error. Opposite-pair fields in unrestricted labels and the singleton costs remain uncontrolled. In particular this does not remove the hard-coverage matching penalty or establish a fixed positive vacancy-price bound.

## Replay

Exhaust all Q2/Q3 square-free graphs and sample sixteen Q4 graphs. For every axis and crossing mask enumerate all deletion labels. Independently check literal square exclusion and vacancy counts on every Q2/Q3 assignment and the extreme Q4 label assignments. Compare true and reduced minima, and the expected phase and singleton-only minima, at six rational prices; verify the local degree inequality on all attaining masks, the pointwise wedge bound, and exact small-price identities. Exact result:

{"schema":1,"graphs":{"2":15,"3":2902,"4":16},"row_masks":155800,"label_assignments":217086,"literal_repairs":193796,"pointwise_wedge_bounds":217086,"optimal_degree_checks":448898,"price_gap_checks":105600,"exact_small_price_checks":105344,"strict_reduced_gaps":0,"strict_fair_gaps":0}

The replay uses finite arithmetic only; the general proof is the trimming and wedge argument. No new kernel certificate, unrestricted proof, 683-edge witness or publication.
