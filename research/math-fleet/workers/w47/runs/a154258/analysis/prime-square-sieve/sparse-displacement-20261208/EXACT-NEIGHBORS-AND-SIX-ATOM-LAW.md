# The two exact closest competing shifts on all but O(log m) original inputs

Keep S and S_m from TYPICAL-SHELL-POWER-GAPS.md. Let u=F_i+F_j² be eligible with i,j≥6 and |i−2j|≥68. Call the summand with the smaller exponent (i for ordinary, 2j for squared) the small summand. Then the immediately preceding and following distinct elements of the same parity in the entire infinite set S are obtained by leaving the larger summand fixed and replacing the smaller one by its previous and next index with the same Fibonacci parity. This is an exact integer formula. In S_m the hypotheses exclude at most O(log m) index pairs, and all the remaining original shifts have globally unique representations.

## Why no other shift can intervene

Write a=min(i,2j), b=max(i,2j). Changing the small index by at most three in either direction while preserving its Fibonacci parity produces two eligible shifts on the prescribed sides of u. Their distances are each at most α^(a+6), since F_k≤α^k. Set B to the larger of these two integer distances. The norm-cluster proof of FULL-SHELL-DIFFERENCE-STABILIZATION.md applies to any shift v=F_s+F_t² with |v−u|≤B. Its starting cursor T may be chosen as the least integer with α^T>14(5B+11). Since 14(5B+11)≤224 α^(a+6) and α^12>224, we have T≤a+18. The large original exponent b exceeds T+48 and therefore belongs to a high zero cluster. That cluster has diameter at most 36 and cannot contain the smaller original exponent. It contains the large positive original term and either one or both of the negative competing terms.

If there is one negative term in the cluster, equality of two positive algebraic monomials forces the same type and exponent: the norms of 1 and √5 have different absolute values, whereas α is a unit. Thus the large coordinate is unchanged. With that coordinate fixed, the other index must preserve Fibonacci parity to have v≡u modulo 2. Monotonicity of F_k for k≥2 proves that the nearest choices of this type are the two stated adjacent indices.

If both negative terms are in the high cluster, take its trace. The ordinary monomial has trace 5F_i, and the squared monomial has trace 5F_j²+2(−1)^j. The identity makes 5 times the difference between v and the sole large original summand an integer of absolute value at most four. Thus v equals that large summand itself. This lies strictly below the proposed predecessor, because the latter adds a positive, admissible smaller summand. It cannot intervene on either side. This proves the exact nearest neighbors. Applying the same cluster argument with B=0 (or the preceding dichotomy with v=u) also proves uniqueness of the original indices. The fixed-width strips i,j<6 or |i−2j|<68 contain O(log m) pairs in the full square shell.

## Six directional ratios and exact tie frequency

Let X=F_k^e be the smaller summand, with e=1 for ordinary and e=2 for squared. If k≡r modulo 3, its adjacent like-parity indices are k−h₋ and k+h₊ with (h₋,h₊) equal to (3,3), (2,1), (1,2) for r=0,1,2, respectively. Consequently

    G₋=F_k^e−F_(k−h₋)^e,       G₊=F_(k+h₊)^e−F_k^e.

As k grows, the ordered pair (G₋/X,G₊/X) tends on its class to (1−α^(−e h₋), α^(e h₊)−1). For a uniformly chosen distinct eligible input in S_m the limiting law has these six atoms:

| Small summand | k mod 3 | e h₋ | e h₊ | Mass |
|---|---:|---:|---:|---:|
| ordinary | 0 | 3 | 3 | 1/8 |
| ordinary | 1 | 2 | 1 | 3/16 |
| ordinary | 2 | 1 | 2 | 3/16 |
| squared | 0 | 6 | 6 | 1/8 |
| squared | 1 | 4 | 2 | 3/16 |
| squared | 2 | 2 | 4 | 3/16 |

Indeed either small-coordinate orientation occupies half the exponent square up to O(log m) boundary pairs. Among the eight admissible classes of (i,j) modulo 3, two have the smaller index in class zero, three in class one and three in class two. These fixed residue counts hold with the same proportions in either orientation triangle. The Binet ratios converge uniformly away from bounded k, and bounded-index strips have vanishing mass.

For an ordinary small term with k≡1 modulo 3, the two differences are exactly equal to F_(k−1) by the recurrence. For r=2 the previous step has length one and the next has length two, so the former difference is strictly smaller. For r=0 both steps have length three and the strictly increasing Fibonacci increments give a strictly smaller preceding difference. Squaring preserves the strict comparison and converts the equality in r=1 into a strict comparison as well, because (A+d)²−A²>A²−(A−d)² for d>0. Hence with H=log_α m, exactly (3/16)|S_m|+O(H) offsets have a tie, and (13/16)|S_m|+O(H) have the predecessor strictly closer. The successor is strictly closer on at most O(H) offsets. Translating back to r=m²+u−v reverses the directions. On this 13/16 portion, the first possible competing odd residual is uniquely above the prime square; on the 3/16 portion the closest residuals occur symmetrically above and below. These formulas concern possible candidates and impose no primality assumption on them.
