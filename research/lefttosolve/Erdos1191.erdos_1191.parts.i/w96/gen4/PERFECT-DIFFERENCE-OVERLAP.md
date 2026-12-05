# Preserving one quarter of a prescribed Sidon set in a perfect difference set

Let a perfect difference set mean a subset of the nonnegative integers in which each positive integer occurs as a difference exactly once. Write X(x) for the number of positive elements of X at most x.

**Theorem.** Let S be an infinite Sidon set, F be any finite Sidon prefix, and let S₁,S₂,… be any countable family of infinite subsets of S. There is a perfect difference set A starting with precisely the marks of F such that
$$
  \lim_{x\to\infty}\frac{(A\cap S)(x)}{S(x)}
  =\lim_{x\to\infty}\frac{A(x)}{S(x)}=\frac14,
  \qquad
  \lim_{x\to\infty}\frac{(A\cap S_i)(x)}{S_i(x)}=\frac14 \quad(i\ge1).
$$

More precisely, given any positive function ω tending to infinity, A can differ from a single circle-rotation selection of S on only o(ω(x)) marks through x. Consequently its critical lower and upper limits are each exactly one quarter of those of S, including the extended endpoints. With a positive prescribed prefix, A can be chosen to consist entirely of positive integers.

Cilleruelo and Nathanson proved a density comparison with S(x/3). Chen and Fang subsequently obtained a comparison at the scale x/2. Those conclusions already imply that the zero-critical-lower-limit conjecture reduces to perfect difference sets. Here the selected marks stay at their original integer positions. The theorem also prescribes their relative frequency simultaneously on a countable list of subsets. These are research notes and a mathematical proof, separate from the pinned Lean certificates.

[Cilleruelo and Nathanson, *Perfect difference sets constructed from Sidon sets*](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf) · [Chen and Fang, *Dense perfect difference sets constructed from Sidon sets*](https://doi.org/10.1016/j.jcta.2026.106239)

## Two arcs

On the circle ℝ/ℤ let I=(3/8,5/8), and let J be the open interval of radius 1/8 about 0. Both I+I and J+J lie in the open interval of radius 1/4 about 0. I+J lies in the disjoint open interval of radius 1/4 about 1/2. Thus among marks in the two arcs a sum of different types cannot equal a sum from a single type.

Choose an irrational α in a sufficiently small positive interval so every αf for f in F lies in J modulo one. Metric Weyl equidistribution permits one such α that is equidistributed along S and simultaneously along each Sᵢ. The [elementary mean-square proof](METRIC-WEYL-THINNING.md) has an exceptional set of measure zero for each sequence. Let T₀ be the marks of S with α-phase in I. They have relative density 1/4 along every sequence in the list, and infinitely many lie in every nonempty subarc of I.

If H is a finite Sidon set of J-marks and T is a Sidon set of I-marks, two conditions suffice for their union to be Sidon. Their positive difference sets must be disjoint, and their sets of unordered sums, including doubles, must be disjoint. The first condition gives uniqueness between mixed sums by subtraction. The second excludes equality between a sum of two H-marks and a sum of two T-marks. The arc calculation excludes the other possible equalities.

Initially take H=F. Discard marks of T₀ at or below 2 max(F∪{0}) so F is the exact initial segment and its sums cannot equal two tail marks. For each positive difference of F that also occurs in the remaining tail, discard the upper endpoint of its unique pair. The resulting H∪T is Sidon, with only finitely many initial deletions.

## Filling a missing difference

Process the positive integers g=1,2,… in order. Keep a record of the two endpoints realizing each earlier g. If g is already represented, record its endpoints and leave the sets as they stand. Otherwise let B=max(H∪{0}). New J-marks will be larger than 4(B+g+1), and can be taken arbitrarily far beyond all previous recorded endpoints and all earlier insertion scales.

* If the circle distance of αg from 0 is less than 1/4, the intersection J∩(J−αg) has nonempty interior. Irrationality of α gives arbitrarily large integers m with phases of both m and m+g in J. Adjoin both to H. The enlarged H is Sidon. Old, mixed, and entirely new sums lie in disjoint magnitude ranges. Two mixed sums from different new marks could coincide only if g were an old difference, which it is not.
* If the distance exceeds 1/4, I∩(J−αg) has nonempty interior. Choose an arbitrarily large surviving t in T with phase there, and set m=t+g. Only finitely many tail marks have been deleted at this stage, so the required t exists. Adjoin just m to H, which remains Sidon by its separation from the old H. The new pair (t,m) realizes g. Irrationality rules out the boundary distance 1/4 for every positive integer g.

In both cases denote the enlarged finite set by H′. Two finite lists remove every possible conflict with T.

1. For each newly introduced positive difference of H′ represented in T, delete its upper endpoint in T. There is at most one such pair for each difference. Differences between a new and an old H-mark are at least m−B. In the two-new case their mutual difference g is absent from T.
2. For each newly introduced unordered sum of H′ represented as a sum of two T-marks, delete the larger T-mark, also when the pair is a double. There is at most one such unordered pair. Each new sum is at least m, so the deleted endpoint is at least m/2.

All deletions are at or above m/2. In the one-new case, the distinguished mark t=m−g survives. If t were the upper endpoint for a new difference m−f, the other endpoint would be f−g, so g would already occur between f and that mark. If t were the larger endpoint for a new sum m+f, the other endpoint would be f+g, again giving an old realization. A representation of 2m involving t has other endpoint t+2g>t. These exhaust the lists. In the two-new case both distinguished endpoints belong to H′ and remain there. The two conditions from the arc calculation now hold for H′ and the reduced tail, so the union is Sidon.

Choose m/2 strictly above every previously recorded endpoint and record the new pair. Each g therefore has a permanent representation. In the limit A is the union of all inserted and prescribed marks with all tail marks that survive. Any finite violation of the Sidon property in A would occur in the Sidon union at a finite stage after its last insertion. This also treats the case of finitely many insertions.

## How many original marks change

Number actual insertions by k, skipping the stages at which g was already represented. Before insertion k there are at most |F|+2(k−1) finite marks. The numbers of new difference labels and new sum labels at this insertion are each at most 2|H|+3. Their total through the first k insertions, including the inserted marks themselves and initialization, is O((|F|+k+1)²). Deletions from insertion k occur only at or above mₖ/2.

Choose the insertion scales so mₖ/2 strictly increases. Require that for every x≥mₖ/2 each of ω(x), S(x), S₁(x),…,Sₖ(x) is at least (|F|+k+1)⁴. Each requirement is eventual and the construction permits arbitrarily late choices. For mₖ/2≤x<mₖ₊₁/2 only changes through insertion k matter. Hence the symmetric difference of A and T₀ through x is simultaneously o(ω(x)), o(S(x)), and o(Sᵢ(x)) for every fixed i. If there are only finitely many insertions the same conclusions follow immediately. Equidistribution of T₀ gives the asserted ratios. Counting zero differently changes all counts by at most one.

The two arcs and the one-new-mark case are what permit the exact quarter. For arcs of the same form with an I-arc of length b centered at 1/2, the entire interior of the complement of I+I−I is a J-arc of length 1−3b centered at 0. Two J-marks can supply phase differences of distance below 1−3b from 0, and a J-mark and an I-mark cover distances above b. Their two ranges meet for b≤1/4. This accounts for the constant in this construction and leaves the optimal possible overlap open.

## Finite replay

The [repair checker](check_perfect_overlap.py) exercises all eligible candidate insertions in 60 deterministic finite samples. It checked 4,539 one-mark and 16,059 two-mark repairs, including 18,553 repairs with an actual deletion and 1,970 hits on a doubled-mark sum. It checks every remaining positive gap, verifies that the distinguished mark survives, and checks the minimum cutoff for each deletion. These tests cover the local repair; the infinitary existence argument is given above.
