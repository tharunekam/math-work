# Exact strictness of the reference-comparison excess

Continuation of 2035850307f3d8e7bbde6911c8e549e796d7fdff. Keep the notation R_* and R_0 for arbitrary slices B,C, shared directions J.

For each X=B,C let L_X(J) be the span in F_2^X of the parallel-pair differences e_x+e_(x+a)+e_u+e_(u+a), where both unordered pairs lie in X, have direction a in J, and are distinct. Then
    rank R_* - rank R_0 >= rank L_B(J) + rank L_C(J).             (1)
In particular, for the pair multiplicities p_a,q_a,
    rank R_* - rank R_0 >= max_{a in J}(p_a-1) + max_{a in J}(q_a-1),
with maxima defined to be zero when J is empty. Equality rank R_*=rank R_0 holds **if and only if** p_a=q_a=1 for every shared direction. This makes the extra repeated-direction cost strictly positive whenever a shared direction repeats, even if the nonshared directions are arbitrarily heavy.

Proof. Apply the linear marginal map F_2^(B×C) -> F_2^B direct sum F_2^C, sending a grid basis vector e_(x,y) to (e_x,e_y). Every rectangle is in its kernel. For an occurrence of direction a, its incidence row maps to the pair incidence in B and pair incidence in C, regardless of which of the two alignments was used. Thus any comparison row maps to a pair difference in L_B(J) and one in L_C(J). Conversely for any two B pairs in direction a, choose the same C pair of direction a for both comparisons. Their occurrence difference is in row(R_*) and has marginal (B-pair difference,0). The analogous choice realizes (0,C-pair difference). Therefore the image of row(R_*) under the marginal map is exactly the direct sum L_B(J) direct sum L_C(J). Since row(R_0) is in its kernel, the quotient rank is at least the image rank. This proves (1).

For each fixed a, the pairs with direction a in X are disjoint; their incidence vectors are independent. Differences with a fixed reference therefore span a space of dimension p_a-1 or q_a-1. This proves the maxima bound. Any repeated shared direction has a nonzero four-point row, so the rank excess is positive. Conversely if each shared direction has just one pair in each slice, it has exactly two occurrences, whose sole comparison is the rectangle. Thus the row spaces coincide.

The inequality can be inserted into (3) of the previous multiplicity-corner theorem as an additional explicit subtraction:
    delta_A - delta_B - delta_C <= sum_s L(m_s) - (|J|-d_inter) - kappa
                                  - rank L_B(J) - rank L_C(J).
This separates intra-slice affine-plane collisions from the mixed translation geometry. The ranks of these marginal subspaces are at most b+c and do not alone settle an asymptotic quadratic improvement; higher-order quotients of the rectangle kernel remain the next step.

The revised exact audit checks marginal images independently and tests the strictness equivalence on every configuration, including all repeated-direction cases. No external novelty, full root proof, or official checker claim.
