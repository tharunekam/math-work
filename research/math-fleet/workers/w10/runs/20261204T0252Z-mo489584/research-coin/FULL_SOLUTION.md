# Candidate complete solution of MO489584

**Status:** complete paper argument, independently reviewed by the three collaborating research agents; formalization in progress. This is not an official checker receipt or an upstream acceptance. The existing checked Lean files prove only their explicitly named statements.

## The stronger bounded-rank theorem

Let S be a set of positive integers, with a unique shortest multiset representation R(n) of every nonnegative integer n. Put f(n)=|R(n)|, with R(0) empty. If f is bounded, then there is an integer p>0 such that, outside a finite initial interval, S is exactly the set of positive multiples of p.

This stronger statement does not require the doubling-growth condition. It implies that a bounded-rank system cannot have unbounded denomination gaps. Together with the previously checked binary-or-bounded classification, it answers the original question affirmatively.

All multisets below are actual multisets of positive denominations. Every submultiset of a shortest representation is shortest; two equally short representations of the same total are equal. These observations are repeatedly used without any purity assumption on an optimizer.

## 1. A finite period and a maximal rank in its zero class

Suppose f≤h. Choose a common subsequence of initial averaging intervals along which every mean absolute difference between two fixed translates of f converges. This is possible by diagonal compactness, since the set of translates is countable and f is bounded. Their limits define a nonnegative, symmetric, translation-invariant pseudometric d on the natural numbers. The triangle inequality follows before taking limits. A fixed shift changes a finite average by an endpoint error tending to zero.

For a denomination s, f(n+s)−f(n)≤1. Equality holds exactly when s occurs in R(n+s). The signed average of this increment tends to zero by the same endpoint estimate. Thus

    d(0,s) = 2 lim average_n 1_{s∈R(n)}.

For every finite collection T of denominations, summing gives ∑_{s∈T}d(0,s)≤2h. Consequently d(0,s) tends to zero as s tends to infinity through S.

The following elementary isolation argument replaces the compact-group proof in the inherited profile note. A point x which cannot be represented modulo distance zero with fewer than l denominations is isolated from the other distance classes represented with at most l denominations. Prove this by induction on l. For a word containing a sufficiently large denomination, delete that denomination: the induction hypothesis supplies a positive lower distance for the remaining shorter word, while the removed denomination has arbitrarily small distance. The triangle inequality preserves a positive separation. Words using only bounded denominations have only finitely many possible sums, whose positive distances have a positive minimum.

Take the smallest global length bound L for representations modulo distance zero. If L=0, all natural numbers are in the kernel. Otherwise choose x not representable with fewer than L terms and apply its isolation gap to a word representing x+s, for every s∈S. Its distance from x is d(0,s). The latter is either zero or at least the fixed isolation gap. Since it tends to zero, every sufficiently large denomination lies in the kernel.

The kernel is closed under addition and nonnegative subtraction. It contains a positive denomination, so it is the multiples of its least positive element p. Thus only finitely many denominations are outside pℕ, and the proportion of failed p-translations of f tends to zero along the chosen averaging subsequence.

Let H be the eventual maximum of f on the positive multiples of p. Choose h+1 distinct sufficiently large denominations divisible by p. At a sufficiently large zero-class point of rank H, at least one of these coins is absent from its optimizer. Subtracting that coin cannot decrease rank: otherwise appending it would give an equally short optimizer containing it. Eventual maximality then makes the rank remain H. Iterating backwards shows that zero-class rank-H points occur with bounded gaps.

Every sufficiently large zero-class point of lower rank is therefore within a fixed bounded distance of a failed p-translation. If a complete infinite arithmetic progression of such lower-rank points existed, one of finitely many translates of the failed-translation set would have positive density along every sequence of initial intervals. This contradicts its vanishing density along the chosen subsequence. Hence every zero-class rank sublevel below H contains no complete infinite progression of positive step.

The detailed inherited proof is in prior/fresh/BOUNDED_RANK.md; the simplified finite-average and isolation proof is in profile/CESARO_FINITE_KERNEL.md. Only the conclusions just stated are needed. Exceptional residue minimizers, binary masks, and a stabilized tail gcd are unnecessary for this solution.

If H=1, every sufficiently large positive multiple of p has rank one and belongs to S. Since all large denominations are divisible by p, the stronger theorem follows. H=0 is impossible for positive amounts. It remains to rule out H≥2.

## 2. Few bad extensions at every submaximal rank

Scale the variable denominations by p: D={s/p:s∈S, p divides s}. Continue to measure ranks in the original system by g(n)=f(pn). For q<H and a negative integer u, or a nonnegative u with g(u)≥q, define

    T_q(u) = {s∈D : u+s≥0 and g(u+s)≤q}.

Every nonempty finite subset J of T_q(u) satisfies g(u+ΣJ)≤q. At a smallest failing subset, appending each omitted coin to an optimal payment for its deletion would produce the same unique optimum of length q+1. That optimum would contain every distinct coin in J. Deleting them would represent the negative amount pu, or represent pu in fewer than q coins, respectively. Both conclusions are impossible.

A second finite lemma says that a cube at a nonnegative base is entirely of rank at most q if all faces of size at most q+1 have that property. A first failure would have at least q+2 labels but an optimizer of size q+1 containing all of them. If T_q(u) contained q+2 disjoint nonempty equal-sum blocks, these two lemmas would let the whole low cube shift indefinitely by their common sum. This would give a full infinite low-rank progression, excluded in Step1.

An elementary repeated subset-sum pigeonhole argument forces q+2 such blocks from sufficiently many labels at most X. Therefore, uniformly in u,

    |T_q(u)∩[1,X]| ≤ L(X),  L(X)=O_H(log(2X)^A)

for a fixed exponent A. See structural/ALL_RANK_BAD_LINKS.md. The two nonnegative finite-cube propagation statements are already checked in FiniteCube.lean; the signed and protected-deletion statements are separate formalization inputs. The recent sunflower theorem is not needed.

## 3. Critical coin counts and a large signed incidence count

Write M(X)=|D∩[1,X]|. Classify a nonoptimal ordered j-word by its first nonoptimal prefix. At the failed extension, the next coin has at most L(X) choices. The other positions are unrestricted. For j≤H the total is therefore O_H(M(X)^(j−1)L(X)).

There are at most H!HX optimal ordered H-words whose labels are at most X. It follows that M(X)=O_H(X^(1/H)). Conversely count ordered H-words by their total, at most X. Except for finitely many initial amounts, every original zero-class optimum has at most H coins. Mixed optima use at least one coin from a fixed finite exceptional set and thus cover O(M(X)^(H−1)) amounts. Lower-rank optima and repeated-coordinate words contribute the same order. Adding the bound for nonoptimal words yields

    B_H(X) = H! X + O_H(X^(1−1/H)L(X)).

Finite Abel summation gives the corresponding positive Laplace asymptotic. The elementary Laplace-moment/Tauberian consequence is

    M(X) ~ C X^(1/H),  C=(H!)^(1/H)/Γ(1+1/H)>0.

For the formal construction only one-sided lower bounds in finitely many fixed proportional intervals are needed. analytic/ANALYTIC_DEPENDENCIES.md gives a finite-sum and polynomial-minorant derivation, avoiding any appeal to an unformalized Karamata theorem. analytic/FiniteLaplace.lean formalizes the cutoff-independent Abel estimate; it is still a checker input until its own receipt is saved.

Put q=H−1. For any prescribed fixed K, there are arbitrarily large X with at least a constant times X/L(X) negative integers d having K distinct labels s≤X with g(d+s)=q. One proof counts q positive labels minus a final label in the strip [−2εX,−εX]. The limiting density of the sum of q scaled labels is a positive constant times y^(−1/H), while the final-label density is a positive constant times y^(1/H−1). Their product integrates to a constant times ε log(1/ε). Choose ε first so that this exceeds any required K, then let X grow. Nonoptimal numerator words, even after choosing the final label, contribute only O(M(X)^qL(X))=o(X). Every retained (d,s) has at most q! ordered numerators by uniqueness.

counterexamples/SIGNED_LOCAL_MASS.md independently verifies the constants and order of limits. counterexamples/SIGNED_GRID_LOWER.md supplies an entirely finite-grid alternative: each of arbitrarily many fixed dyadic scales supplies a constant times the common strip width in incidences. This alternative avoids weak convergence and simplex integration. The uniform row bound L(X) then gives the asserted number of rich offsets.

## 4. A protected label gives a nonincreasing path

For each rich d choose k=H+1 distinct partners. All singleton shifted totals have exact rank q, and all nonempty face totals have rank at most q. Fix any one protected label i in a face J of size at least two.

If every possible deletion of a different label made the rank strictly smaller than the full-face rank, appending each deleted label would recover the same unique full-face optimizer. It would contain every label of J except i. Removing these at least one coins would give a representation of the singleton amount d+i with fewer than q coins, contradicting its exact rank q. Hence at least one other label can be deleted while its removal does not decrease rank.

Iterate these deletions down to i, then reverse them. This gives a path from d+i to the full total along which rank never increases. This works for every protected i, with a possibly different ordering of the other labels. No Ramsey theorem is needed. See structural/PROTECTED_DELETION_PATHS.md.

## 5. Two incompatible counts

At fixed top t=d+Σ_i s_i, retain the increasing k-tuples just chosen. Deleting coordinate i leaves a projection encoded by the protected path starting at

    y=t−Σ_{j≠i}s_j=d+s_i.

Sorting its labels recovers the projection, even though the path order varies. There are O(M(X)^q) possible low-rank starting amounts up to kX: every original optimizer uses at most q coins from the scaled set or the fixed finite exceptions. At every path step the next label is one of at most L(X) bad extensions at the current actual rank. Thus the total number of paths, summed over tops, is

    P=O_H(M(X)^q L(X)^(k−1)).

The finite discrete Loomis–Whitney inequality bounds the number of k-tuples at top t by P_t^(k/(k−1)). Summing and using ΣP_t^a≤(ΣP_t)^a for a>1 gives an upper bound

    O_H(M(X)^((H−1)(H+1)/H) L(X)^(H+1))
      = O_H(X^(1−1/H²) log(2X)^O_H(1)).

The rich-offset construction gives at least a constant times X/L(X) distinct retained configurations; d is recoverable from the top and its tuple. A fixed positive power of X dominates every fixed power of its logarithm, so these bounds are incompatible.

An equivalent formal route tags each selected k-set with its top. Its entire (k−1)-shadow is encoded by the same protected paths. The pinned Mathlib Kruskal–Katona theorem can supply the needed comparison using only integer powers and binomial coefficients. This replaces the Loomis–Whitney step in implementation without changing the argument's mathematical conclusion.

Therefore H≥2 is impossible, proving the stronger bounded-rank theorem.

## 6. Return to the registered theorem

The inherited, pinned-Lean-checked theorem `OMA.CoinMaximum489584.binary_or_bounded_shortest_lengths` applies under the original positivity, doubling-growth, and uniqueness hypotheses. It gives either the powers of two or a finite global bound on all shortest lengths. The latter forces eventual arithmetic-progression denominations by the theorem above, contradicting the original unbounded-gap hypothesis. Hence S is exactly the powers of two.

## Formal completion still required

The paper dependencies and independent audit are saved with this document. The formal construction must still connect finite-average distance, the period and low-progression exclusion, quantitative bad-link counting, ordered-word counting, analytic interval lower bounds, and the finite shadow comparison. Individual helper receipts do not certify that connection. Keep `official_checked=false`, omit `publisher-ready.json`, and retain the research lease until the exact registered statement has passed the official checker or an explicit unfinished handoff is made.
