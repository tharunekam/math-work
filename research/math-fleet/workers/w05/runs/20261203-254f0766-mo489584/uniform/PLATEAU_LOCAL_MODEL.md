# Arbitrarily long locally unique plateaus with pairwise disjoint optima

Paper result for scope control, 2026-12-03. This construction has unbounded shortest length and does not have global UniqueSSR. It is not a counterexample to the registered conjecture.

**Proposition.** Fix an integer H≥3. There is a single infinite set S containing all positive powers of two, including 1, such that:

1. Every denomination has a larger denomination at most twice its size, the denomination gaps are unbounded, and each positive difference between two denominations occurs at most once.
2. For arbitrarily long intervals [N,N+L], every integer in the interval has exactly one representation of length at most H. It has length H. The L+1 different multisets are pairwise disjoint, are squarefree, and consist exclusively of arbitrarily large denominations. Consequently every submultiset of each is itself uniquely shortest for its total.

This excludes an upper bound for the length of such a plateau based only on local uniqueness of the top-rank representations and their submultisets, denominator growth, or even the Sidon difference hypothesis. It does not rule out an upper bound using global shortest-representation uniqueness and bounded rank simultaneously.

## One stage

Write P for the powers of two, and let F be any previously added finite set such that P∪F is Sidon (every equality of two two-term sums is trivial as an unordered multiset). Begin with F empty. Fix L, and choose a large integer scale T. Use independent integer variables

    N in [T,2T],   x_ij in [T/(4H),T/(2H)]  (0≤i≤L, 1≤j≤H−1).

Put y_i=N+i−sum_j x_ij. For T sufficiently large these are positive and lie between T/2 and 3T. Prescribe the H-tuple U_i consisting of the x_ij and y_i. Its sum is N+i. All incoming denomination values exceed any previously fixed bound if T is sufficiently large.

Exclude coincidences between any two labeled new denominations, and between a new denomination and one of P∪F. These impose proper affine equations, since the expressions in the independent variables are distinct affine forms with nonzero linear parts and H≥3. Only powers up to 3T enter these tests.

For each 0≤t≤L exclude every other representation of N+t using ≤H members of P∪F together with the newly labeled denominations. For this test powers larger than 3T are irrelevant. After substituting for y_i, every unintended multiset gives a proper affine equation or an identically false equation. Indeed, if the coefficients of all variables vanish, writing a_ij for the multiplicity of x_ij and b_i for the multiplicity of y_i gives

    a_ij=b_i for all i,j,   and   sum_i b_i=1.

The multiset therefore already contains one entire U_i; the length cap leaves no room for any other denomination, and numerical equality then requires i=t.

Finally, exclude every nontrivial equality of sums of two denominations that uses a newly labeled one. It suffices to test powers ≤6T once T>max F. If the largest number in a proposed nontrivial equality exceeds 6T, it is a power q, all other smaller denominations are ≤q/2, and a side containing q sums to more than q. The opposite side must also contain q, so cancellation makes the equality trivial. For the bounded tests, let a_ij and b_i now be signed multiplicity differences between the two sides. An affine identity requires a_ij=b_i for every i,j and sum_i b_i=0. If some b_i is nonzero, one side contains all H distinct labels of U_i, impossible with two terms. Thus all coefficients vanish individually, the new labels cancel, and the remaining equality among the old constants is trivial. Here for each side the number of remaining old terms is the same, and the Sidon hypothesis on P∪F covers the two-term case. The starting set P is Sidon by uniqueness of binary digits: a sum of two distinct powers has exactly two set bits, and a repeated equal pair has exactly one bit identifying its summands.

There are O_{H,L,F}((1+log T)^max(H,4)) tests, since only the old power labels acquire additional possible values as T grows. In dimension D=1+(H−1)(L+1), each nonconstant affine equation excludes O_{H,L}(T^(D−1)) lattice points by fixing all but one variable with nonzero coefficient. The full independent box contains at least c_{H,L} T^D lattice points for sufficiently large T. Hence a choice avoiding every undesirable equation exists.

The resulting enlarged set is Sidon and any multiset using ≤H coins at the plateau totals is exactly the prescribed U_i. Uniqueness of every submultiset follows by substitution into U_i: a shorter replacement would shorten U_i and a different equal-length replacement would give a different H-multiset of the same sum.

## Iteration and limits

Iterate with L→∞, always taking T so all newly adjoined denominations exceed all previous plateau totals. This preserves earlier uniqueness statements, because all coins are positive. Preserve a fresh arbitrarily large unmodified dyadic gap between consecutive stages by taking T sufficiently large that the gap is above all earlier exceptional coins and below all incoming ones. Every alleged two-pair collision in the infinite union would have appeared at a finite stage. The ratio condition follows immediately from the included powers of two.

The stage scales may also be chosen so the counting function of the completed S is O(log(2+x)). At stage j precompute the cumulative number of added labels up to the end of that stage, and require log(T_j/(4H)) to exceed this cumulative number. For x between the first new denomination of stage j and that of j+1, the total number of extra denominations up to x is at most that cumulative bound ≤log x; below the next stage this bound is preserved. For any fixed q the number of sums of at most q coins up to x is then O_q((1+log x)^q), so shortest lengths are unbounded. The construction includes actual nonbinary denominations and has a first departure, hence the earlier maximum-principle theorem independently shows that global UniqueSSR must fail somewhere.

The model deliberately allows unrestricted behavior away from the protected intervals. A global argument that uses recurrence or occurrence density of typical plateaus could still distinguish a counterexample to the registered theorem from this model.

## Supplement: enforce the local bounded-rank tests at every proper subtuple

For any fixed H≥3, L, and W, a single stage starting with P as the old set can in addition enforce the following stronger local data. For every nonempty proper submultiset U of any prescribed U_i, with q=|U|, require for all −W≤t≤W that

* when t≥0 and q+wt(t)≤H, the only shortest representation of sum(U)+t is U+binary(t), of length q+wt(t);
* in every other case, the only representation of length at most H has size H and contains new large coins exclusively.

In the first case there can be longer, nonminimal representations of size ≤H using noncanonical binary expansions; they are harmless. The second condition produces a bounded-rank window in both directions. It implements in particular all the simultaneous positive-offset subtuple-saturation tests up to the requested W. This supplement is a family of models for arbitrarily large fixed L,W; it does not assert the supplement at every stage of the single infinite model above.

To see feasibility, start with the labeled first-stage tuples as above. A representation of length ≤H can identically equal sum(U)+t using those labels and P only if its new-label part is exactly U. In detail, subtract the labeled multiplicities of the target U and compare coefficients of all x_ij and N. The signed multiplicities for each entire U_i must all equal an integer b_i, with sum_i b_i=0. If some b_i<0 then the representation would have removed every member of that entire U_i from U, impossible since U is proper and all labeled tuples are disjoint. Thus all b_i=0, and the old constants have to sum to t. The ordinary binary representation is uniquely shortest in P. This also shows that two different proper subtuples cannot have identically equal affine linear parts. Their linear parts cannot agree with N either: the same kernel computation against a full U_i would require removing all of some full tuple from the proper subtuple. The only way two tested amounts with a fixed proper U are identically equal is that their offsets agree.

For each marked target sum(U)+t that needs a new H-tuple, introduce H−1 independent new integer variables of size between T/(100H²) and T/(50H²) and the final variable constrained to equal that target minus their sum. All new values are positive of size comparable to T. Use independent variables for different targets. Coefficient comparison at the fresh variables shows that any representation using any part of one such fresh tuple and identically equaling an old target must contain its entire H-tuple. Since this uses every slot, the fresh tuple can represent only its own marked amount. In a two-versus-two sum relation the same coefficient comparison forces complete cancellation of all fresh terms, since H≥3. The independent lattice box and the O((log T)^max(H,4)) hyperplane avoidance therefore go through in the enlarged finite dimension. Avoid coincidences of any two target values whose affine forms are different as further proper equations. For a candidate shortest representation using only old labels, exclude all accidental proper-equation alignments exactly as at the first stage, and retain the identically valid binary refinements. This proves the stronger local model, while preserving the ratio property, unbounded gaps, and Sidon differences.

Accordingly, simultaneous normal forms of all proper submultisets, locally bounded rank on their windows, disjoint supports of neighboring top-rank totals, and the arithmetic restrictions on individual denomination differences can all occur together on windows of unbounded prescribed size. A full proof must use a global property that is absent here, for example rank control on all integers or constraints linking many separately located plateaus.
