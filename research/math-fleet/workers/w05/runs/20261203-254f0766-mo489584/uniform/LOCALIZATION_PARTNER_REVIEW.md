# Independent review of localization and squarefree augmentation

Reviewed 2026-12-03 against coin/fresh/RANK_LOCALIZATION.md and coin/fresh/PARTNER_AUGMENTATION.md. I find their mathematical statements sound as written. The additional uniform finite count below does not prove finiteness of every bad-partner set.

## Localization and pair counts

For a fixed q<H and doubled step c, failure of a single finite radius would give points x_j with x_j,x_j+c∈A_q at distances tending to infinity from A_(q−1). For each fixed length L take a suitable one of these points, with a buffer of more than (L+3)c. Every A_q vertex used then has rank exactly q, and deletion of either c or 2c is impossible inside the buffered window. The two augmentations from successive points of the progression are genuinely distinct. This constructs arbitrarily long step-c progressions in A_q; the interval locations may vary with L, which is sufficient for positive upper Banach density. The radius may depend on q and c. For the displacement |s−c|, choose a further buffer for the fixed s and the first radius. At the common augmented point the step-c localization applies to the closer original A_q point; transferring the bound to the other one adds only the fixed displacement. The stated uniform alternative keeps this last bound at the indicated endpoint, without claiming a bound independent of s at the opposite endpoint.

Quadratically shortening pairs with sums ≤X are O(S(X)+1), by fixing one summand a and using the bounded multiplicity of the denomination difference a. Other unordered pairs are determined by their sums. Localization places each problematic noncoin sum in the fixed-radius neighborhood of A_1, which has O_R(S(X)+1) points up to X since S(X+R)≤S(X)+R. In counting two-sum representations at both ends of a fixed shift, totals outside S have at most one pair representation; the coin totals' multiple representations can be summed over the coin endpoint. If both endpoints are coins the number of possible endpoint pairs is at most two globally for fixed c, and each particular endpoint has finitely many two-sum representations. The resulting constant may depend on c and S.

## Squarefree augmentation and cited result

If a (q+1)-term optimum existed at d+sum F under the bad-partner assumptions, deletion of each distinct member in turn forces that member into the same unique optimum. For |F|≥2 this yields a representation of d shorter than q (or immediately more than q+1 forced coins). Repeating elements cannot be handled by this induction. Sequential selection of one successful augmentation to retain U is valid because whenever all remaining candidates fail, the squarefree subset lemma contradicts the prescribed final rank.

The obstruction for a realized forbidden difference uses exactly one fixed radius for all translations of its two witness subsets, which can be taken disjoint from all of the translating generators. At q=2 the approximants are coins at all sufficiently large translates. Their differences in a fixed finite positive range contradict the denomination difference bound.

I checked the publisher's primary abstract for Hegyvári, Hennecart and Plagne, *A proof of two Erdős conjectures on restricted addition and further results*, DOI https://doi.org/10.1515/crll.2003.055. It gives both distinct asymptotic-density claims invoked by the note. Adding 0 converts the representation convention. Restricted H-sums using the added 0 lie in the already upper-Banach-null lower layer. Simultaneously requiring typical ranks at finitely many translates and requiring a finite set of denominations absent excludes only zero upper Banach density, so there remain infinitely many squarefree top-rank sums. The background works for each fixed U_i, but their respective subsets W_i need not agree. Positive upper asymptotic density of unrestricted rT would imply positive upper asymptotic density of its restricted counterpart, impossible here; the deduction does not assert the stronger Banach version.

The tail-count proof is uniform over changing translates by the definition of upper Banach density zero. Taking X=Y/2 puts all those many denominations in [Y/(2H),Y], proving that their sum up to Y divided by Y tends to infinity. The preliminary powers-of-two ratio condition guarantees coverage by finite subset sums before the deletion threshold, and the lower bound on the sum of predecessors gives enough margin for any fixed number of subsequent deletions.

## A uniform finite-degree consequence

Fix rank-two d. Suppose T(d) contains two finite subsets F,F' with distinct sums separated by a localizable g, and put w=|F∪F'|. Write F_0 for whichever has smaller sum. If R=R(2,g), then

    |T(d)| ≤ w+4R+3.

Indeed with no unspent u>R, at most R positive unspent partners exist. Otherwise fix such a u outside F∪F'. For every other unspent v, the squarefree closure and localization give a point z∈A_1 within R of

    d+sum(F_0)+u+v.

Since d+sum(F_0)+u>R, z>v and is a denomination. The positive difference z−v belongs to one fixed interval of 2R+1 integer values, each realized by at most two denomination pairs. There are therefore at most 4R+2 choices of v, plus u and the witnesses. This proof deals with finite and infinite T simultaneously.

In particular if a fixed doubled coin c belongs to T(d), one may take F empty and F'={c}, giving |T(d)|≤4R(2,c)+4. If d=c+e has rank two, doubling c shows c∈T(d). By the established matching property, c+e does have rank two for every denomination e≠c, since c already has its self-partner. Thus the graph of bad triples with a fixed doubled c, on vertices e∈S other than c, has uniformly bounded maximum degree. Its upper bound applies on arbitrary finite subsets, improving the earlier total count over initial intervals to a per-vertex bound. A finite union of such graphs still has bounded maximum degree; inside every infinite subset of denominations one can greedily select an infinite subset on which every pair augments each member of any prescribed finite set of doubled coins.

No argument here places a doubled coin, or any other bounded-size forbidden-difference witness, into every infinite putative T(d) for arbitrary d. In particular the squarefree density of the full S, or growth control for all S, is not a density or growth lower bound on that particular subset T(d).

## Addendum on the two subsequent sections

The auxiliary Sidon-only construction in PARTNER_AUGMENTATION.md checks out. The inclusion of zero means every old K_F, already a sum of two positive coins, cannot itself be an old coin. Independent tagged X_F coefficients force an identically equal pair of affine sums either to cancel the same labels or to use a complete new tagged pair. Its only other potential identical expression t+v is excluded by the previous property. An open cone outside finitely many proper linear kernels contains integral directions after scaling a rational point, as required. The construction does not purport to retain the root's global hypotheses.

The nonempty signed-offset subset induction also checks out. Every nonempty subset has nonnegative translated total, a hypothetical minimum q+1 forces all its distinct members into one multiset, and deletion would either represent a negative d or represent rank-at-least-q d with fewer coins. The case |F|>q+1 is already impossible from cardinality. At q=2 the two translated two-sums are separated by the fixed forbidden |d|; fixing one u>R+|d| gives positive actual differences from the other generators v to the near-denominations. The claimed max(R+|d|,4R+3) bound follows.
