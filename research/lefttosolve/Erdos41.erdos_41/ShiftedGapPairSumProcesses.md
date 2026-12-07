# All integral shifts of the joint gap and pair-sum observables

Let A be an ordinary B₃ subset of the nonnegative integers. Write D and C for its positive site gaps and its pair sums (including doubles). At root t>0, a rational coordinate q>0 and an integer offset v, the gap bit tests tq+v∈D and the sum bit tests tq+v∈C. Sample integer roots uniformly along a multiplicative Følner sequence. In a limiting configuration let T and S be the sets of affirmative gap and sum coordinates in ℚ_{>0}×ℤ, respectively. Only the rational coordinate changes under multiplicative rerooting.

Adjoin the fixed zero-coordinate fibres T₀={0}×D and S₀={0}×C. The following is the exact necessary system for every A, and it is simultaneously attained by universal rows as described below:

* Within T∪T₀ there is no relation X+Y=Z whose first coordinate on Z is positive.
* In (T∪T₀)+(S∪S₀) there is no equality X+Y=Z∈S (here X is from the first family, Y from the second).

Thus at positive rational coordinates this is a sum-free gap configuration, and adding any present gap to any present sum cannot yield a present sum. Interactions with the zero-coordinate fibres encode exactly which fixed old gaps and pair sums force exclusion. No restriction on the actual all-zero fibre alone is asserted. Finite lists of offsets can simply restrict the observations to those lists.

## All positive-coordinate triples and the anchored coincidences

For three positive-coordinate labels with a valid sum of their offsets, the proofs for the unshifted observables work word for word at an enlarged window. Namely, for each fixed assigned offset v take the integer indices j≤M with tj+v∈D or tj+v∈C as appropriate. A gap Schur relation among these labelled indices gives three actual gap edges forming a triangle. A gap-plus-sum comparison gives one actual gap edge joining the two endpoints opposite the common site of the two pair-sum representations. This follows by comparing three-term multisets, as proved in *StationaryGapPairSumLaws.md*. Each finite collection of lists contains O(M) distinct labelled edges; each edge can occur under at most a fixed number of the tested types and offsets. Hence each relevant additive comparison has O(M^(3/2)) numerical solutions. Colored arithmetic removal on the integer index window, followed by the dilation average, excludes it in the stationary law. Offsets can be negative: indices whose proposed actual gap is nonpositive do not enter its gap list. [StationaryGapPairSumLaws.md](StationaryGapPairSumLaws.md)

The remaining possibilities have one first coordinate zero. If h∈D is fixed, it has a unique old edge x,y. When m,m+h are both positive gaps, their two edges concatenate with that edge. At least one endpoint of the variable part is x or y, so the possible m form a finite union of translates of A or its reflection (including the finitely many interior cases). When m,m+h are both pair sums, the same old edge has a common pair summand z and m=x+z or m=y+z according to which endpoint is lower. Finally, if b=c+e∈C is fixed, d∈D and d+b∈C, the shared-summand comparison with the old fixed pair shows d+c∈A or d+e∈A. Each resulting set lies in finitely many translates/reflections of A. Any such set has O(√M) points on an M-term arithmetic progression uniformly in step and base, up to its fixed number of components, by Sidon. The mean along any multiplicative Følner sequence is therefore zero. Taking a countable union proves the claimed restrictions at every coordinate and offset.

Explicitly, two gap bits at (q,v),(q,w) cannot coexist when |v−w| is an old positive gap. Two sum bits obey the identical exclusion. A gap bit (q,v) and sum bit (q,w) cannot coexist when w−v is an old pair sum. The old values may come from sites arbitrarily far from the physical observation.

## Finite lists of shifts with an arbitrary fixed initial row

Fix finite sets V,W of observed gap and sum offsets, and an initialized finite B₃ row F. There exists an infinite B₃ row A⊃F realizing every invariant law allowed by the two conditions with the old ledger D_F,C_F on these finite lists. Its actual positive gaps and pair sums can be made to agree with those of F, respectively, on all relevant finite fixed tests

    (|V−V| ∪ |W−W|)∩ℕ_{>0},            (W−V)∩ℕ.

Permanently veto each absent such label for the corresponding test. Retain finite positive/negative configurations infinitely often at widely separated integral scales L after clearing rational labels. For a positive gap at (d,v) use sites g, g+Ld+v; for a positive sum at (s,w) use f, Ls+w−f. Every gadget has an independent tag. Its two sites can be chosen in a host of lower density >1/2 and above any prescribed finite threshold by the finite hyperplane avoidance argument in the unshifted construction.

Here are the full changes in the formal collision check. After cancelling common sites, a gap tag contributes one signed step Ld+v per paired slot. A sum tag contributes a complete pair Ls+w on one side, using two slots.

* With no full pair, three steps balancing in their L-coordinate must also balance in their offset coordinate if all three slots are used; that is exactly a prohibited T+T=T relation. Two steps with opposite leading labels can balance with one old difference only if the difference of their offsets is an old gap, an anchored prohibition. Equal leading label and equal offset is a cancellation in the same tag. A single nonzero step cannot balance in L.
* With a full pair on each side and one gap step, equality requires the mixed relation T+S=S in both coordinates. If the two full pairs have no intervening gap step, their leading labels must agree, and a difference of their offsets must be an old site gap unless the same tag cancels.
* With a full pair on only one side, L can balance only against one opposite gap step with the same leading label. The two remaining old sites must sum to the pair offset minus the gap offset. This is exactly the old-pair-sum prohibition. For equal comparisons with fewer than three slots the missing old entries are handled directly by slot count, or by padding with a common old site.

All identities of a tested gap or pair sum against a same-scale negative bit or old veto are controlled by tag uniqueness and the nonzero L coefficient on each intended new length. The old veto lists and sparse greedy scheduling therefore give A(x)≫x^(1/5) through all cutoffs. Fillers need only lie in the requested host, with F kept in full regardless of its location.

## Every offset on one universal row with its endogenous ledger

For all integral offsets at once, enumerate every finite two-coordinate positive/negative pattern infinitely often. At a visit, skip a pattern if a positive-coordinate prohibited relation is specified or if its affirmative bits already conflict with an anchor in the current finite row. Otherwise protect the finitely many potential old anchors whose future presence would make its affirmatives incompatible: the required absences are positive differences of the specified offsets within each type and nonnegative pair-sum differences across the two types at equal leading coordinates. Only the relevant equal-coordinate pairs are used. By the acceptance test each such protected label is absent now. Add the pattern and its prescribed negative bits by the same generic-tag construction. Sparse scheduling allows all finite lookahead sizes and all permanent vetoes and maintains the greedy exponent.

Every finite pattern compatible with the final row's actual old ledger was compatible with every earlier ledger, and hence recurs unboundedly often at integer scales. Finite sampling on disjoint translated Følner boxes, as in the previous joint theorem, gives every invariant law allowed by this very row's zero-coordinate fibres. The construction does not prescribe an arbitrary infinite ledger independently of the row that realizes it; the classification at any given finite list of shifts with a fixed finite initial ledger is the preceding theorem. [StationaryMultiplicativeGapLaws.md](StationaryMultiplicativeGapLaws.md)

This describes exact shifted correlations of gap and pair-sum bits under multiplicative averaging. The unrestricted Erdős 41 counting root remains open.
