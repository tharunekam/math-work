# Weak signed fibres and diffuse sixth moments (w48)

Written mathematical proof, not a pinned Lean verdict. This addresses the repeat-only obstruction left in OnlineTwinSquarefreeCollision.md. Let A be a finite or infinite integer Sidon set (unique unordered pair sums including repetitions) with no equality between disjoint triples of six distinct sites (B3-star). Then squarefree triple sums are injective, even without disjointness: a shared summand cancels to Sidon. We give an exact local description of the signed squarefree fibres and a uniform weighted sixth-moment estimate. Neither assertion assumes cubic height.

## 1. Proper signed fibres

For t in Z let r(t) count words (P,m) with P a two-element subset of A, m in A outside P, and sum(P)-m=t. Two distinct words in a fibre cannot have a common positive site: cancellation would give an equality of nonzero ordered differences, which is unique by Sidon. Nor can they have a common negative site, by pair-sum uniqueness. If their supports were disjoint, moving the negative sites across would give a forbidden six-distinct equality.

Thus every pair of distinct words meets in one or two opposite-role sites. Direct an arc from word i to word j when the negative site of i belongs to the positive pair of j. Since the positive pairs are pairwise disjoint, every outdegree is at most one. Each unordered pair of words requires an arc in at least one direction. Applying this argument to any finite subfamily of r words gives r(r-1)/2 <= r. Hence r(t)<=3, also for an infinite A. If r=3, all three pairs have exactly one crossing and the digraph is a directed three-cycle. The words have precisely six distinct sites, three shared cycle sites and three private positives. More explicitly, for distinct x_i,y_i (i modulo 3) the words can be written x_(i-1)+y_i-x_i=t and y_i=t+x_i-x_(i-1). In particular sum y_i=3t. If r=2, the possibilities are a single crossing or a double crossing. This classification is exact, not an average bound.

The bound three is attained. Take A={1,20,400,7601,8019,8380} and t=8000. The three cycle equations are 400+7601-1=1+8019-20=20+8380-400=8000. Direct exact enumeration of all unordered pairs with repetitions and all squarefree triples verifies the Sidon and B3-star hypotheses. The companion checker verifies this example and affine translates/dilates.

## 2. Exact incidence identity

For finite A, define C5 to count unordered disjoint equal triple words of types (2,1) and (1,1,1), C4 of types (2,1) and (2,1), C30 of types (3) and (1,1,1), and C3 of types (3) and (2,1). Types describe multiplicities within a word. All nontrivial equalities are disjoint by Sidon, and these four types exhaust them: two squarefree words cannot collide, and two triples with all entries equal cannot collide in Z.

A single-crossing pair of proper signed words has the form a+b-c = d+e-a, with five distinct sites. It corresponds to 2a+b=c+d+e. Conversely each such equality yields exactly three single-crossing pairs, by the choice of c from the squarefree side; all three pairs are distinct. A double crossing has the form a+b-c=c+d-a with four distinct sites, and corresponds bijectively (up to exchanging the two words) to 2a+b=2c+d. In particular,
    sum_t binom(r(t),2) = 3 C5 + C4.
The three-cycle fibres contribute three single crossings, never double crossings. The map from a fixed repeated anchor a and a prescribed site c on the squarefree side to the residual proper signed word d+e-b=2a-c has fibre size at most three. For fixed a and the singleton b on the repeated side, at most one squarefree word is possible. This role-specific bound is uniform in the location of all sites, including arbitrary separated shells.

## 3. Weighted sixth-moment stability

Let w_a be arbitrary complex weights of finite support on A; put S_j=sum_a |w_a|^j for j=2,4,6. For each unordered word W of length three let m(W) be 6,3,1 according to its type, and w(W) the product of its three weights including multiplicity. Parseval gives
    E = integral_0^1 |sum_a w_a exp(2 pi i a theta)|^6 dtheta
      = sum_s |sum_{W: sum W=s} m(W) w(W)|^2.
The exact diagonal contribution is
    T = 6 S_2^3 - 9 S_2 S_4 + 4 S_6.
Indeed the terms with three distinct indices have coefficient 36, the terms with exactly two distinct indices coefficient 9, and the one-index terms coefficient 1 in the unordered expansion. Put U_a=|w_a|. For each collision type let Q_i be the sum, over unordered word equalities of that type, of the product of all six U factors. The absolute off-diagonal defect is bounded by the positive quantity
    B = 36 Q5 + 18 Q4 + 12 Q30 + 6 Q3.
Thus |E-T| <= B. For nonnegative weights equality E-T=B holds.

The following estimates, including their constants, require no height or n bound:
    Q5 <= S_2 S_4,
    Q4 <= (1/2) S_2 S_4,
    Q30 <= (1/4) S_2 S_4,
    Q3 <= S_2 S_4.

Proof of Q5. Orient each equality as 2a+b=c+d+e. AM-GM gives U_a^2 U_b U_c U_d U_e <= U_a^2 (U_b^4+U_c^4+U_d^4+U_e^4)/4. For fixed a every site occurs at most once in the singleton-b role and at most three times in the squarefree side, by Section 2. Therefore the sum of the bracket over all collisions anchored at a is at most 4 S_4. Sum with weight U_a^2.

Proof of Q4. Count each equality twice, oriented 2a+b=2c+d. The map to (a,c) is injective since d-b=2(a-c) and nonzero ordered differences in A are unique. The map to (b,d) is also injective, since a-c=(d-b)/2. Cauchy-Schwarz gives the doubled weighted sum at most
    (sum_(a,c) U_a^4 U_c^4)^(1/2)
    (sum_(b,d) U_b^2 U_d^2)^(1/2) <= S_4 S_2.
Here the bounding sums extend over all ordered pairs, not just collision pairs.

Proof of Q30. Orient as 3a=b+c+d. At most one unordered squarefree word occurs for each a. Since a,b,c,d are distinct, AM-GM gives U_a^3 U_b U_c U_d <= U_a^2 (U_a^4+U_b^4+U_c^4+U_d^4)/4 <= U_a^2 S_4/4. Sum over a.

Proof of Q3. Orient as 3a=2b+c. For fixed a,b there is at most one c, and for fixed a,c at most one b. Bound U_a^3 U_b^2 U_c by (U_a^4 U_b^2+U_a^2 U_b^2 U_c^2)/2. The first sum is at most S_4 S_2 by injectivity into (a,b). For each a, Cauchy-Schwarz and the partial bijection b to c give sum_(b,c) U_b^2 U_c^2 <= S_4. The second sum is also at most S_2 S_4.

Combining, B <= (36+9+3+6) S_2 S_4 = 54 S_2 S_4. In particular for nonzero weights,
    |E/S_2^3 - (6 -9 S_4/S_2^2 +4 S_6/S_2^3)| <= 54 S_4/S_2^2.
This controls the actual absolute sum of all nontrivial ordered weighted collision terms, not only their possibly cancelling total for one Fourier polynomial. It holds simultaneously for arbitrary adaptive weights, with no random choices.

The mixed six-slot version follows as well. For nonzero slot weights v_j (j=1,...,6), normalize each by its own l2 norm and put U=sum_j |v_j|/||v_j||_2. The absolute nontrivial ordered collision sum with these six separately normalized slots is at most the same collision sum with U in every slot, because each slot factor is bounded pointwise. Now S_2(U)<=36 and S_4(U)<=6^3 sum_j ||v_j||_4^4/||v_j||_2^4. Multiplying back the six norms, the normalized mixed error is at most 54*36*216 times the sum of those six normalized fourth moments. This is a deliberately nonoptimized uniform constant. It covers signed Fourier correlations by moving the negative slots across an equality. It covers disjoint shell masks, varying phases and independently chosen diffuse weights.

## 4. Consequence and limitation for the root

For uniform weights on n sites, the exact sixth energy of a Sidon B3-star row is 6n^3+O(n^2), with the same leading term as a true B3 row. The error stays relatively small under ANY diffuse weighting for which S_4/S_2^2 tends to zero. This transfers the leading sixth-moment input to weak parents without asserting that exact zero-defect arguments transfer. Conversely, a leading-order diffuse sixth-moment argument alone does not see the difference between exact zero primitive triple collisions and a quadratic repeat-only count on weak parents.

The quadratic error order cannot be improved for general weak rows without another hypothesis. For m independent positional powers x_i=10^i (i=0,...,m-1), T0=10^m, take A={x_i, 2x_i+T0}. All squarefree subset sums are injective: the lower digit at each position records its two independent binary choices, with coefficient in {0,1,2,3}. For ordinary pair sums the top digit counts how many shifted sites occur; within each of the three types the lower digits uniquely identify the pair, including repeats. There are at least binom(m,2) distinct equalities 2x_i+(2x_j+T0)=2x_j+(2x_i+T0). Thus C4 and the uniform sixth off-diagonal defect can be quadratic in n=2m. These are exponentially wide finite examples, not bounded-cubic counterexamples.

The exact all-budget reduction from the preceding run leaves existence of a bounded-cubic Sidon B3-star row as equivalent to linear C6 on an arbitrary bounded-cubic row. The present result explains why a diffuse-moment proof may not remove repeated summands: even very small relative sixth defect permits quadratic repeated collisions. A decisive additional argument must use cross-scale control of the signed-fibre crossings or the exact repeat-only supports at linear scale; this theorem does not prove that such control follows from cubic height. No root proof or disproof, no upstream filing, no Lean certification.

Regression: verify_weak_signed_fibre_moment.js, commit c18f1272deb84287f8399d1d3a83e54b34d12bd0. Exact BigInt enumeration of pair sums, all unordered triple words, proper signed fibres, all pair crossings, four collision types and independently computed weighted energy. It includes exhaustive subsets of [0,12], deterministic random rows, eight shifted doubled free donors and the sharp three-cycle example and its affine images. It tests four signed/unequal weight assignments for every qualifying weak row. These finite checks do not prove the general theorem; the preceding proof supplies that argument.
