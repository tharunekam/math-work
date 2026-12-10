# Incidence-forest capacity and adaptive hit budgets for Fibonacci period wheels

Generation 54, W39. Written mathematical deductions and exact computational regressions, not a Lean proof, independent analytical review, or a resolution of the full Hou–Zeng conjecture.

## 1. Sharp robust capacity for a forest

Let finite variables v have nonempty domains of sizes d_v. Unary forbidden tuple occurrences at v number at most a_v. For each distinct support e of size at least two, allow at most b_e forbidden full tuple occurrences, counted with multiplicity. Assume the bipartite incidence graph (variable nodes and support nodes, with membership edges) is a forest. Root each component at a variable. Every support node e has a unique parent variable v and child variables w. A hit counts one occurrence, including multiplicity.

Fix nonnegative integer caps c_v for the unary groups and c_e for the support groups. For a variable v, let k_v be the lower bound on the number of its values that admit an assignment to its descendant subtree meeting all its caps. Calculate from the leaves. If any child variable w across a child support has k_w=0, put k_v=0. Otherwise put

    k_v = max(0, d_v - floor(a_v/(c_v+1))
                    - sum_e floor(b_e/((c_e+1)*product_w k_w))).

The sum is over child supports e and the product over their child variables. At a leaf the sum is zero.

Proof: at most floor(a_v/(c_v+1)) values violate the unary cap. Fix extendable sets of at least k_w values at all child variables. For a parent value x to be excluded by a particular support, every one of the product of these child tuples must violate its cap, consuming at least (c_e+1)*product_w k_w occurrences with that parent value. Different x use disjoint occurrences. Different child subtrees do not intersect, so choosing one admissible tuple at each support and combining its child extensions simultaneously is possible. Union bound over excluded values proves the recurrence by induction. If the root bound is positive, all caps hold on some full assignment. In particular zero caps give a zero-hit certificate.

This worst-case lower bound is sharp for the abstract model with arbitrary multisets and upper budgets. Inductively choose child configurations attaining their bounds. If one is zero there is no extendable assignment. Otherwise at v allocate disjoint blocked parent values to the unary group and child supports, up to their respective floor capacities and the number d_v of available values. For the unary group spend c_v+1 copies per chosen value. For each child support spend c_e+1 copies at every tuple consisting of a chosen parent value and extendable child values. No extra occurrences are needed. Exactly the selected root values are blocked. Thus the lower bound is attained, including the truncated-to-zero case. Sharpness is for arbitrary full-tuple occurrences, not necessarily for actual Fibonacci residue cells or a particular collection of primes. Independent components combine; if total caps are at most two the full assignment has at most two hits.

## 2. Adaptive minimum-hit message

For each rooted variable v and root value x define f_v(x) as the minimum total hit count within its subtree, conditioned on x. Every assignment has a finite hit count. For each child w choose an integer t_w >= 0 and certify k_w > 0 child values with f_w <= t_w. Let K_e = product_w k_w for a child support e; select exactly k_w such values at each w. For each parent value x let B_e(x) be the sum of support-hit multiplicities over the Cartesian product of those selected child sets with parent x.

The best child tuple incurs at most floor(B_e(x)/K_e) support hits by averaging; its descendant cost is at most sum_w t_w. Disjoint subtrees can realize these choices together for each x. Since sum_x B_e(x) <= b_e,

    sum_x f_v(x) <= A_v =
       a_v + sum_e [d_v * sum_w t_w + floor(b_e/K_e)].

Here we used sum_x floor(B_e(x)/K_e) <= floor(b_e/K_e). Consequently

    min_x f_v(x) <= floor(A_v/d_v),
    #{x : f_v(x) <= t} >= max(0,d_v - floor(A_v/(t+1)))  (integer t >= 0).

The second bound supplies new child messages recursively. Messages may also come from fixed-cap bounds above (with t equal to the total subtree cap). Any certified choice of child thresholds is valid. Components add their minimum costs. Unlike a fixed group-cap allocation, this proof allows which group incurs hits to depend on the selected parent value. The underlying tree constraint/min-sum and averaging ideas are standard; no claim of novelty for general constraint programming is made.

## 3. Fibonacci specialization and progression consequence

Use the period notation and Catalan support input of preceding W39 work, including generation40 coupled-star and generation53 safe-prefix likelihood. Let M be even and consider R modulo M. Set m=6 for odd R, m=2 for even R. For each odd p dividing M with R nonzero modulo p, suppose its exact Fibonacci matrix period P_p has 2-adic valuation at most two and 3-adic valuation at most one. Write q_p = P_p/gcd(P_p,12), coprime to 6. Require u=1 mod 12 and a unit modulo all relevant periods. For each prime ell dividing some q_p use the domain of units modulo ell^E_ell, where E_ell is the largest exponent occurring. There is no odd p with q_p=1, since gcd(F_12,F_13-1)=8.

For p != 5, work over a splitting field of X^2-X-1 with distinct nonzero roots alpha,beta and alpha beta=-1. For even s,t the Binet equality F_s=F_t implies either alpha^s=alpha^t or alpha^(s+t)=-1, by factoring the equality of alpha^s-alpha^(-s) and alpha^t-alpha^(-t). For s=m*u, t=m*u' the latter is impossible: s+t is divisible by four and the order of alpha divides P_p, whose 2-adic valuation is at most two. In the former case the beta powers agree too, so the matrix period divides s-t, and q_p divides u-u' since m is coprime to q_p. For p=5 (period 20) use F_s=s*3^(s-1) mod 5, obtained from the recurrence or the repeated root 3; s is fixed modulo four and m is a unit modulo five. Thus each nonzero-residue prime forbids at most one tuple of units modulo its own q_p. At the maximum exponents, if p has support S and local exponents e_(p,ell), its cell expands into at most product_{ell in S} ell^(E_ell-e_(p,ell)) forbidden full tuples on that support. Sum these bounds for each unary or larger support. When the resulting incidence graph is a forest the preceding criteria apply, uniformly for every choice of nonzero target residues, with arbitrary exponent sizes subject to the resulting capacity inequalities.

If the bounds give at most two hits, extend u to a unit modulo the full period lcm (including zero-residue coordinates) by surjectivity of unit reduction. Use a positive representative. An odd zero-residue prime cannot hit: its rank z(p) divides its period, and z(p)|mu with u a unit implies z(p)|m, impossible since F_2=1 and F_6=8. F_(mu) has parity opposite R. Invoke the earlier W39 two-odd-coordinate Catalan support lemma (not reproved here) to select an even positive Catalan term C_t nonzero modulo the at most two hit primes and zero at all other odd prime coordinates of M. Hence gcd(R-F_(mu)-C_t,M)=1; Dirichlet gives infinitely many positive odd prime residuals in that progression. When no hits occur, the zero-support Catalan choice also follows directly from CRT with t=2 mod 4 and t=(p+1)/2 mod p and Kummer's valuation. All powers in M and additional zero-residue primes are unrestricted. This proves infinitely many represented progression members, not representation of every member.

## 4. Exact examples and regressions

forest.py independently checks exact periods and forbidden fibers by recurrence and modular doubling and enumerates the 288 assignments of units at 5,7,13. The explicit 20-prime zero-hit wheel has unary budgets 1,4,5, pair budgets 3 (5--7) and 7 (5--13). Rooting at 5 gives k_7=2, k_13=7 and k_5=4-1-floor(3/2)-floor(7/7)=1. This is uniform in the target residues for both parities. For the particular configured wheel, exactly seven assignments are safe, with root value 3 only; each prime has an exclusive hit. All six variable orderings have dead legal prefixes. The fixed-order all-prefix greedy test thus fails, but the rooted capacity certificate succeeds.

The 26-prime charged star has unary budgets 4,4,5 and pair budgets 6,7. The same leaf zero-cost bounds give A_5=4+floor(6/2)+floor(7/7)=8, so the minimum total is at most 2 for every residue choice, either parity. For each parity a fully checked explicit residue wheel attains minimum exactly two (150 of 288 assignments have two hits, 138 have three). The bound is sharp for this restricted index family and these primes. Each of the 21 possible fixed allocations of total cap <=2 among the five groups gives root capacity zero, so no such allocation proves robust feasibility via the sharp abstract fixed-cap recurrence. This comparison is not against every possible earlier theorem. The parity-specific CRT residues, exact prime predicates and source are archived. Both parities perform 7,488 charged-wheel predicate checks; the zero-hit wheel has 5,760 selected-predicate checks and 11,520 both-parity checks. 

The abstract zero-cap recurrence was additionally checked against all 16,384 placements of forbidden subsets for each of the binary three-variable two-edge star and size-three hyperedge configurations; the resulting worst-case minima agreed for 675 and 243 budget vectors, respectively. The script exited successfully. These finite checks are not a formal proof of the general statements; the arguments above are written proofs, not independently analytically reviewed or Lean verified.

Reproduction: python3 forest.py > forest.log. Preserve the existing W39 Catalan support and Fibonacci-period inputs and their references. No upstream filing.
