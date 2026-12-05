# Trivial stabilizer of a balanced thirteen-point projection

**Theorem.** Let D be a Steiner 2-(66,6,1) design. Suppose a 13-point subset X meets every block in 0, 1, or 3 points. Assume each point outside X lies on one or two blocks meeting X in three points. Then every automorphism preserving X as a set is the identity. Even without the assumption on outside points, no involution of D can preserve X as a set.

Each pair of X is on a unique triple in X, so the 26 triples form a Steiner triple system. Call their parent blocks secants. Each x in X lies on six of these secants and on seven tangents, blocks with one point of X. A point outside X on s secants lies on 13−3s tangents and on 2s exterior blocks. There are 78 outer slots among the secants, hence under the balance assumption 25 of the 53 outsiders are on two secants.

## Fixed points of an involution of D

Any nonidentity automorphism of D fixes at most 16 points. Choose p with image q distinct from p. Every line through p containing two fixed points must equal its image and hence contain q. The twelve lines through p other than pq each contain at most one fixed point, and pq contains at most four. A setwise stabilizer of X acts faithfully on X under the balance assumption. An element fixing X pointwise fixes every secant and each doubled outsider as the intersection of its two secants, giving at least 38 fixed points.

For an involution write F for its even number of fixed points. Let n_t count invariant lines containing exactly t fixed points, for t=0,2,4,6. Each pair of fixed points determines one invariant line. Each swapped pair of points also determines one invariant line, and an invariant line with t fixed points contains (6−t)/2 swapped pairs. Thus

    n₂ + 6n₄ + 15n₆ = binom(F,2),
    3n₀ + 2n₂ + n₄ = (66−F)/2.

An invariant line containing a swapped pair has t≥F−12 by applying the twelve-line bound at that pair. For any t≥2 with n_t>0, write tn_t=Fq+r with 0≤r<F. Among the n_t sets of t fixed points the total number of intersections of pairs of sets is at least (F−r)binom(q,2)+r binom(q+1,2), by convexity of the binomial coefficient in the degrees. Since two blocks intersect in at most one point, this quantity is at most binom(n_t,2). Fixing one of the t-lines also gives

    sum over s=2,4,6 of (n_s−[s=t]) binom(s−1,2) ≤ binom(F−t,2).

Indeed each other invariant s-line has at least s−1 fixed points outside the chosen line, and the resulting pairs are distinct. Enumerating the two displayed linear equations and inequalities for 2≤F≤16 gives the following possibilities. These rows express necessary conditions only.

| F | Possible (n₀,n₂,n₄,n₆) |
| ---: | --- |
| 2 | (10,1,0,0) |
| 4 | (10,0,1,0) |
| 6 | (0,15,0,0), (10,0,0,1) |
| 8 | (1,13,0,1) |
| 10, 12, 14, 16 | none |

The accompanying standard-library checker reproduces the table. In particular an involution fixes at most eight points, and if it fixes eight there is exactly one line with six fixed points and no line with four.

## Prime orders on the inner triple system

The fixed points of an automorphism of the inner system are closed under taking the third point of a pair. A proper subsystem with f≥1 points has f≤6. Indeed, choose x outside it. For each subsystem point y the line xy has a distinct third point outside the subsystem and different from x. Thus 13≥2f+1. For f≥2 the pair and replication counts of a Steiner triple system require f≡1 or 3 modulo 6. A nonempty proper fixed set therefore has size one or three.

For a nontrivial inner involution suppose first there is one fixed point. Each of the six swapped pairs lies on an invariant triple through that point. All remaining triples occur in orbits of two; their three points come from three distinct swapped pairs. Label the two elements of each swapped pair 0 and 1. Each representative triple has an even number of pairs of differing labels. Switching representatives flips all three labels, preserving these differences. But between each two swapped pairs the two edges of equal labels and the two edges of opposite labels form separate matching orbits. To cover all four edges, an odd total of one opposite-label matching is required for each unordered pair of swapped pairs. The total binom(6,2)=15 is odd, a contradiction.

Consequently a nontrivial inner involution fixes three inner points on one triple T. There are five swapped pairs of inner points. Each determines its own invariant triple with a single fixed inner point; T is the sole other invariant triple. The numbers of these five triples through the three fixed inner points are odd because each fixed point is on six inner triples, including T, and all noninvariant ones come in pairs. Their counts are therefore 3,1,1. Some fixed point x is on four invariant secants. Each invariant secant has one or three fixed outsiders, and secants through x have disjoint outside parts. There are at least four fixed outsiders. Since their number is odd and the involution of D fixes at most eight points total, there are exactly five fixed outsiders and F=8. The secant above T contains four or six fixed points, hence must contain six. Three of the five fixed outsiders are now on that secant and cannot occur on any other line through x. The three other invariant secants through x require three distinct fixed outsiders, but only two remain. An involution fixing all inner points would fix at least thirteen points, also impossible. This proves the assertion about involutions without any balance assumption.

An inner element of order three fixes exactly one inner point by the fixed-set bound and congruence modulo three. Its invariant triples consist of whole three-cycles, so there are at most four, and their number is 26 modulo three. Thus precisely two triples are invariant. Every fixed outsider has one or two secants, all invariant. Each invariant secant has zero or three fixed outsiders among its outside slots. The number of fixed outsiders is at most six and is 53 modulo three, hence is two or five. Two could not fill even one fixed secant. With five, they must all lie on invariant tangents through the fixed inner point, since no invariant inner triple contains it. A fixed tangent has two or five fixed outsiders. Partitioning five into allowable sizes forces all five onto one tangent. A pair among these five already shares an invariant secant. This contradicts pair uniqueness.

An inner element of order five fixes exactly three inner points, and the ten others form two orbits A,B of length five. The three fixed points form one triple. The five further triples through any fixed point are a single orbit. Their free endpoints must form a matching between A and B: taking both from the same free orbit would cover each of that orbit's points twice at the fixed point. The three fixed points therefore use 15 of the 25 A–B pairs. The remaining ten triples form two orbits of length five and must cover the remaining ten A–B pairs. A mixed triple contributes two A–B pairs. Thus exactly five of the ten triples are mixed. The other orbit would consist of five triples wholly inside A or wholly inside B, covering 15 distinct pairs among five points, which is impossible. Inner prime orders seven and eleven force respectively six and two fixed inner points, contrary to the fixed-set bound.

Finally an inner element of order thirteen is a 13-cycle and fixes no secant. At least one of the 53 outsiders is fixed. Its one or two secants must be invariant, giving a contradiction. The faithful projection stabilizer embeds in the symmetric group on 13 points. Any nonidentity finite group has an element of prime order. All possible prime orders have been excluded, proving the theorem.

To replay the arithmetic, run `python3 -B fixed_points.py` and compare its output to `counts.json`. The argument constrains direction designs with the specified projection. It makes no existence or nonexistence claim for the requested 133-point space.

## Lean verification of the arithmetic step

`FixedLines66.lean` proves that arbitrary natural line counts satisfying the displayed equations and inequalities narrow to the table, including F=0, and that F=8 forces (1,13,0,1). The source uses only Lean's standard library. The stored checker receipt reports exit status zero with warnings as errors, Lean 4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, and only propext and Quot.sound in both axiom audits. The incidence arguments deriving its hypotheses, and the remainder of the stabilizer theorem, are the mathematical proof above.
