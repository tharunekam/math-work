# The sharp nonnative autocorrelation of an ordinary pair-sum set

Let A be a finite N-site ordinary B₃ set of integers, S=A+A including doubles, D its positive differences, and r(d)=|S∩(S−d)|. For d>0,

    r(d)=N                 if d∈D,
    3r(d)≤2N+1             if d∉D.

For an odd d outside D one has the sharper 3r(d)≤2N. The coefficient 2/3 is attained exactly along every stage N=9k of one infinite ordinary B₃ sequence at the fixed nonnative discrepancy 1. The additive one is also necessary: at a second fixed nonnative discrepancy 2 one infinite sequence has stages N=10+9k attaining 3r(2)=2N+1.

The native identity is the unsigned slice law in JointGapSumTranslationLimits.md. For d outside D, every record s,s+d has unique unordered bottom and top pairs Q,P by Sidon uniqueness. These pairs have disjoint sets of sites; sharing a site would make d a native difference. No two different top pairs across the records can share a site. Indeed, if they were {u,v} and {u,w}, write their bottom pairs as Q and Q′. Equality of their discrepancies gives the equal three-multisets [v]+Q′ and [w]+Q. Since v is outside its own bottom Q, v=w, and Q=Q′. Similarly the sets of sites in distinct bottom pairs are disjoint. There are thus at most 2N available site incidences, counting top and bottom roles separately and counting a repeated site once per role.

Every record uses at least three incidences, except when both its top and bottom pairs are doubles. In that case d=2(a−b). It is impossible for odd d, and for even d its endpoints are unique because nonzero directed differences are unique. Summing the incidences proves both inequalities. In particular the positive old gap set of a finite B₃ set of size N≥2 is determined by the count test r(d)=N, separated from every false shift by a strict gap.

## Sharp rational-affine nine-site gadget

Index the following coordinates from zero:

    x=(100,290,−115,−7,87,−86,−46,−91,0),
    z=(2,6,4,3,5,−5,−1,−2,0).

On the nine sites d x_i+t z_i+T, the following six top-minus-bottom pair sums equal d for all integer parameters t,T:

    (0,0)−(1,7), (1,2)−(4,4), (3,3)−(0,2),
    (4,5)−(8,8), (6,6)−(3,5), (7,8)−(6,6).

The 165 three-multisets have distinct sums in x, and the nine z coordinates are distinct. The verifier checks these finite facts and all six equalities directly. Define the positive exceptional offsets E to comprise x_i+x_j−x_k−x_l>0 for pair types with z_i+z_j=z_k+z_l. In increasing order E is

    1,2,3,6,8,9,150,151,152,153,154,155,156,157,158,159,
    302,304,305,306,309,310,311,314,315,620.

If a current finite B₃ row F avoids the positive differences dE, one may append another copy of the nine sites while preserving that invariant. First take t sufficiently large and generic, then translate the entire new copy by sufficiently large T. A potential triple collision must use equal numbers of new sites on each side, since otherwise its coefficient of T is nonzero. With three new entries on each side, a nonidentical equality in t cannot persist by the checked B₃ property of x. With two new entries on each side, a collision with equal slopes between distinct new pair types would equate an old difference to an element of dE; an identical new pair cancels. With one new entry on each side, distinct new sites have different slopes; equal new sites reduce to Sidon uniqueness in F. There are finitely many nongeneric parameters to avoid. Every difference within the new block tends in magnitude to infinity with t because its slopes differ; and all cross differences tend to infinity with T. Thus the forbidden finite gap set stays absent. One may preserve site and gap sparsity below any prescribed divergent envelope by moving each stage sufficiently far out.

At d=1 start with the empty row and append k copies. The six distinct records in each copy are distinct across copies by separating T. Also 1∈E, so 1 is nonnative throughout. At N=9k there are at least 6k records, and the proved upper bound gives equality. At d=2 use instead the seed

    (651,532,650,0,267,606,698,456,212,324).

Its 220 unordered triple sums are different, its positive differences avoid all of 2E, and it has seven positive 2-shift records. These are finite integer checks in the verifier. After appending k copies there are 10+9k sites and exactly 7+6k records, attaining the additive-one bound. In the infinite unions the designated nonnative discrepancy still sees infinitely many pair-sum overlaps. Nonnative fixed shifts cannot be discarded merely because their absolute number of occurrences grows.

The code checkers/verify_sumset_shift_codegrees.mjs audits the seed and all coefficient identities, constructs four nested copies of each type, checks every unordered triple, and measures every pair-sum autocorrelation at every observed shift. In the 46-site case it distinguishes 1,035 native shifts among 528,100 nonzero observed shifts and checks exact r(2)=31. The finite computation verifies the explicit witnesses; the universal estimates and infinite extension follow from the arguments above. This is an unsigned counterpart to the positive-gap codegree results and does not assume a cubic deadline.
