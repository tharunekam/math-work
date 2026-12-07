# A joint entropy bound from single-prime and two-prime transitions

Assume a finite positive derivative of the Euler-log distribution at an interior ordinate y. Use the linear prefix label m from largest-prime-ladder.md and condition at width H⁻¹ on Y_H∈y+I/H for a fixed nondegenerate bounded interval I. Then

    liminf Ent(m | window)/log H ≥ 0.32256036004944… .

The number on the right is the exact expression below. The same expression plus one bounds from below the liminf of the conditional mean of log D/log H at nonattained rational centers, where D is the reduced prefix denominator in bridged-prime-congruences.md. These statements use the actual largest prime ranks. They leave the existence of a finite positive derivative open.

## The three alternatives

Write α=30/43, c=15/28, κ=40/59 and γ=9/100. In units of the current log accuracy, let v and u be the first and second largest exponents. A successful exact single step has α<v<1. It pays 2v−1 in current units and continues at relative scale v. An exact pair step has c<v<α and 1/2<u<v. It pays v+2u−1 and continues at relative scale u. The two transition densities are respectively dv and dv du/v by mixed-prime-ladder.md.

Add a single step of lower density for κ<v<α with u≤1/2. It pays 2v−1 and continues at scale v, with its next largest exponent constrained to be at most T_v=1/(2v) in the new units. All three alternatives are disjoint. We always have α<T_v<1 since 2α²<1 and κ>1/2. A prior cutoff T≥α therefore restricts only the exact single step in the current round.

For the lower-density transition we need the BHP estimate with a residual test. Start with a smooth nonnegative test of the ordinate in a small fixed dyad at exponent v. Use the positive lower kernel from lower-laws-for-actual-top-prime-ranks.md and the ordinary odds reinsertion identity. Exclude all previously selected points between the lower edge of the dyad and H before reinserting its one prime. The positivity argument applies before averaging the residual configuration and so keeps any bounded nonnegative statistic of the lower bits. At the coarser scale of this dyad the upper void factors with probability v+o(1), by the smooth tail-removal estimate (2) of largest-prime-ladder.md. Possible extra residual marks in a bounded multiplicative enlargement of the dyad cost o(1) relatively at that scale. Equivalently one can impose the void starting at the lower edge throughout: under the next cutoff T_v<1 it has a fixed power gap from the surviving lower points. Summing dyads gives the lower transition γ dv with the ordinary coarse-scale residual law tested on its next cutoff.

In more detail, compose fixed continuous nonnegative minorants of the coarse profile (γK∫f−δ)_+ before integration. The errors are supported on fixed compact rescaled intervals. Applying the full-law upper derivative bound to these intervals controls the discarded mass uniformly, also with a bounded residual statistic. Let δ tend to zero after a fixed finite number of transitions. The same induction as the two exact cases works for liminf bounds. For the unnormalized condition max≤T_v alone the coarse conditional probability tends to T_v, since T_v>α lies in the exact single-prime range and the complementary probability is 1−T_v. Fixed compact subsets, interior Riemann boxes and slightly tightened cutoffs give the lower bounds for variable v; exhaustion removes the boundary. Every reward is nonnegative on its domain.

## Recurrence and closed expression

Let F_j(T) be the lower expected normalized reward over at most j transitions with the initial top exponent required to be ≤T, including that requirement as an indicator. Take F_0=0. For α<T≤1 the finite-depth induction gives F_(j+1)(T) as the sum of

    ∫ from α to T of [2v−1+v F_j(1)] dv,
    ∬ over the pair domain of [v+2u−1+u F_j(1)] dv du/v,
    γ ∫ from κ to α of [(2v−1)T_v + v F_j(T_v)] dv.

Here F_j is the explicit recursively defined numerical lower bound, not a claim of equality for the full conditional prime process. The bounded positive linear part has sup norm at most R+γ∫v dv<.28, where R is below. Thus the recurrence converges uniformly to its unique fixed point F. The one-step and two-step gains telescope under actual deletions as in mixed-prime-ladder.md. At each fixed depth the final separation bound applies. For a nonattained rational every ratio across a deletion is strictly above 1/2 on compact subdomains (including u/v in the pair case), so the reduced-denominator version of the same fixed-depth bound follows by the bridged congruence theorem. A global uniform baseline log D≥(1−o(1))log H off a power-negligible set and truncation of these bounded rewards suffice in the lower-expectation statement. Then increase the depth.

Only the first integral depends on the prior cutoff. Hence F(T)=F(1)−∫ from T to 1 of [2s−1+sF(1)]ds. Write

    G=α(1−α)+α²−c²−3(α−c)/2+log(α/c)/4,
    R=(1−α²)/2+(α²−c²)/4−log(α/c)/8.

On substituting T_v, the additional constant integrand becomes 1/2−1/(4v), and the coefficient of F(1) becomes v/2+1/(8v). Consequently

    F(1) = (G + γ[(α−κ)/2−log(α/κ)/4]) /
           (1−R−γ[(α²−κ²)/4+log(α/κ)/8]).

This increases the exact mixed-transition bound 0.3218130580307… and keeps the published short-interval inputs of the two existing arguments. See Baker–Harman–Pintz, *The difference between consecutive primes, II*, https://doi.org/10.1112/plms/83.3.532, and the two local proofs referenced above.
