# Joint lattice translation limits of the difference and pair-sum sets

Let A⊂ℕ be an infinite ordinary B₃ set, D its positive difference set and S=A+A (doubles allowed). View all three sets as integer indicators. A joint forward limit is a pair (U,V) obtained by coordinatewise convergence of (D−q_j,S−q_j), with q_j→+∞.

Every joint forward limit has one of the following forms:

* (s−A,s+A), with a single s∈ℤ. Every one of these pairs occurs.
* Neither U nor V has a positive difference in D, and (V−U)∩S is empty.

Moreover there exist arbitrarily sparse infinite ordinary B₃ extensions of every finite B₃ seed for which **all** pairs satisfying the second condition are actual joint forward limits. OldGapTranslationLimits.md gives the difference-only limit and signed blocking argument. The coupled classification uses both the upper and lower orientations of the same genuine high site; the cross exclusion on V−U is additional.

## Two exact native slice laws

For a>b in A and d=a−b one has, over all integers n,

    n∈S and n+d∈S     ⇔     n∈b+A.

Indeed write n=x+y and n+d=z+w. The equality x+y+a=z+w+b forces b=x or b=y, since b≠a. Cancellation gives the displayed form and the converse is immediate.

For a,b∈A, allowing a=b, one has at every n>0,

    n∈D and n+a+b∈S     ⇔     n+a∈A or n+b∈A.

If n=h−l and n+a+b=r+s, then h+a+b=l+r+s with h>l. Match h with r or s. The remaining equality of multisets says l=a or b. The converse follows by directly using the pair h+(other old site). When a≠b the two possibilities on the right are disjoint, because a repeated nonzero difference b−a would force n=0. In particular if 0∈A then S∩D=A∖{0}. At every fixed native sum a+b, the count of mixed hits through H equals m(H)+O(1) for a=b and 2m(H)+O(1) for a≠b, where m(H)=|A∩[1,H]|. The implicit bounds depend only on the fixed sites. In a finite N-site B₃ row the total number of (n,r) with n∈D, r∈S, n+r∈S is exactly N binom(N,2) by the first slice law.

The unsigned law itself **characterizes** B₃ for every nonempty bounded-below integer set A. Assume it for each represented pair a>b. If also d=a′−b′ then b+A=b′+A, hence b=b′ by comparing minima. Unique nonzero directed differences give Sidon uniqueness of pair sums. In a putative nontrivial triple collision choose a larger entry a on one side and a smaller one b on the other, reversing sides if necessary. If there are no unequal cross entries, the two triples are identical. The sums of the other two entries then take the forms n,n+d for d=a−b. The law gives n=b+z, n+d=a+z with z∈A. By Sidon uniqueness both original triples have multiset {a,b,z}. For finite A of size N, the characterization is equivalently |S∩(S−d)|=N at every positive native d. Each b+A is always included, so equality of the cardinalities implies the exact set law. This uses no independent Sidon hypothesis.

## Passing to joint limits

At a true high site h∈A going to infinity, D−h tends locally to −A and S−h tends locally to A. The first limit uses the at-most-two reflected false positives of SignedFullGapSlices.nonnative; an original low site gives all sufficiently high hits. For the second limit, if x∈A then h+x∈S. If x∉A and h+x=r+s∈S then h≠r,s. Comparing two representations of x=r+s−h forces the same negative site by B₃. Thus each fixed x∉A has at most one false positive high site. Translating h by −s realizes the stated canonical pairs.

If V has an old positive difference, the first native law pins q_j to a translate of true high sites; in detail n=q_j+v=b+h_j for a fixed occupied offset v and fixed representing low b. If U has an old difference, the positive D-only native adjacency law from OldGapTranslationLimits.md pins q_j the same way: the alternative with a high site below a fixed old endpoint can hold only at bounded q_j. If there are u∈U, v∈V with v−u=a+b∈S, the second exact native law puts q_j+u+a or q_j+u+b in A. Pass to a subsequence with the same choice. The common high-site limit just established pins both U and V with a single shift. These arguments cover all possible violations of the residual conditions.

For uniform sampling at a center in D∩[1,H] or in S∩[1,H], every subsequential joint distribution is supported on pairs satisfying all the residual exclusions. For each fixed violating pair of coordinates, the preceding laws bound the number of such centers by O(m(H+C)+1) for fixed C. Each of D∩[1,H] and S∩[1,H] has size growing faster than m(H): translate any fixed number of old anchors by the later true sites, using uniqueness of positive differences for D and unique nontrivial pair sums for S. Different anchor translates of A have at most one shared site. Divide the count by the sampling cardinality, then take the countable union of fixed triggers. In contrast, genuine-site centers realize the common positive and negative profiles.

## Sharpness of the residual exclusions

At a finite ordinary B₃ stage F, prescribe finite sets of ones X for D and Y for S at offsets from a large common center q. Assume differences inside X and inside Y avoid nonzero F−F, and (Y−X)∩(F+F)=∅. Introduce an independent base variable b_d for each d∈X and take the two sites b_d,b_d+q+d. Introduce an independent c_s for each s∈Y and take c_s,q+s−c_s. Choose all variables so these sites are positive, distinct and large. This describes a nonempty open region after scaling, for example with all c_s between q/4 and q/3 and all b_d between 2q and 3q.

Only trivial triple identities hold identically in the variables. After cancelling identical sites, vanishing of a b_d coefficient leaves copies of an oriented difference token, using one slot on each side. Vanishing of a c_s coefficient leaves copies of an oriented sum token, using two slots on one side. Each token uses two of the six slots, so there are at most three. Equal q-coefficients force either zero tokens or exactly two with opposite q signs. Two difference tokens or two sum tokens then compare offsets whose difference must be an old difference or zero, using the one remaining slot on each side. Distinct offsets and the within-family exclusions rule this out. One token of each kind equates s−d to the sum of two old sites, forbidden by the cross exclusion. With zero tokens only the old B₃ condition remains. Copies at the same index carrying opposite signs would already have canceled. Hence every unwanted numerical triple equality lies on a proper affine hyperplane.

At the same step forbid any finite set of zero offsets outside X for D and outside Y for S. Only an actual difference gadget has an identically prescribed positive difference q+d, and only an actual sum gadget has an identically prescribed sum q+s, so the extra conditions again remove proper hyperplanes. Choose large integral parameters in the region and outside all these finitely many hyperplanes. All newly formed positive distances can be made arbitrarily large at the same time by separating the linear leading terms of distinct sites. Make false sum entries permanent by choosing all subsequent new sites above the prohibited values. Make each false difference permanent with the two-disjoint-gap blocker of OldGapTranslationLimits.md: two old gaps differing by the prohibited distance and having disjoint endpoints preclude that distance from ever becoming native. The finite blocker step can preserve the other currently forbidden gaps and put all its new sites above the previous prohibited sums.

Enumerate all finite ones/zeros prescriptions infinitely often and realize every prescription eligible at its turn. Any pattern compatible with the final A was eligible at every earlier stage, since F−F and F+F only grow. Diagonalizing on larger finite windows gives every admissible residual pair (U,V) as a genuine joint limit. One may impose any divergent eventual upper envelope on both site and native gap counts by choosing the smallest new site and the smallest new positive difference beyond the cutoff for the entire new finite population. Finite centers are frozen through all future stages, and the count envelopes may be chosen arbitrarily slowly increasing.

The native verifier checkers/verify_joint_gap_sum_limits.mjs compares the two native slice identities against actual sets on three independently triple-checked rows and tests 3,136 symbolic positive-pattern prescriptions on the B₃ seed {0,1,4}. It accepts exactly 314 generic collision-free prescriptions, matching all three combinatorial exclusions. A separate exhaustive test checks the unsigned cardinality characterization on all 8,191 nonempty subsets of the integers from 0 through 12, including sets with repeated native differences. These local recurrence and constructive statements place no lower growth hypothesis on A and do not settle the original zero liminf.
