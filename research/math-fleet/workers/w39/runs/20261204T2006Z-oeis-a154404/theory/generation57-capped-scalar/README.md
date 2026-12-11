# Sharp multiplicity-capped scalar forest messages (generation 57)

Scope: extension of W39 generation 56 (bb52a829fe6e0d7c6f93bb8c414eefbf9de5b292) and generation 55 (4f050a7cb7d0bc42623054090a68e6548bda2636). It addresses conditional progression admissibility, not the full Hou–Zeng conjecture. The underlying discrete convex balancing and tree messages are standard principles, not claimed new as general ideas.

## 1. Exact capped profile theorem

In the rooted incidence-forest multiset model of generation 56, give each unary group a total upper budget a_v and a uniform pointwise multiplicity upper cap h_v >= 0. Give each support e a total upper budget b_e and a uniform full-tuple multiplicity cap h_e >= 0. Budgets and caps are nonnegative integers, all domains are nonempty and finite. Fix a positive integer truncation threshold T. Counts are unweighted. Since truncating every individual occurrence multiplicity at T preserves the capped total cost, a cap >= T is equivalent to no multiplicity restriction.

Let M_v be the greatest possible sum of the truncated minimum-descendant-cost profile at variable v. As in generation 56, a balanced optimum profile with entries floor(M_v/d_v) and ceil(M_v/d_v) is attainable. This continues to hold with all the additional pointwise caps.

For each child support e, write D=d_v for its parent size, p_w for the balanced optimum profile of child w, and
    L_e = sum_w floor(M_w/d_w),
    Q_e = min(T, L_e + h_e),
    Phi_e(t) = sum_y max(0, t - sum_w p_w(y_w)).
Here y runs over the product of child domains. The new scalar edge message is
    q = max{t in [0,Q_e] : D Phi_e(t) <= b_e},
    G_e(D) = Dq                              if q=Q_e,
           = Dq + min(D-1, floor((b_e-D Phi_e(q))/(Phi_e(q+1)-Phi_e(q)))) otherwise.
The variable message is
    M_v = min(d_v T, min(a_v,d_v min(T,h_v)) + sum_e G_e(d_v)).
These expressions are exact. No enumeration of domain values or cost profiles is necessary.

Proof. For arbitrary child profiles c_w, their sums are <= M_w by induction. Their minima are <= floor(M_w/d_w), so testing a minimizing child tuple shows every entry of the capped parent edge vector g is <= Q_e: the minimum child total is at most L_e, and this tuple can receive at most h_e hits. This also covers a child cost already at the threshold, since all costs are capped at T and capping does not change any capped sum. To achieve g(x) the occurrence budget is at least the sum over y of max(0,g(x)-sum_w c_w(y_w)), including when g(x)=T. The generation-56 balancing lemma for convex nonincreasing integer functions, applied to one child at a time, shows this is at least Phi_e(g(x)). For fixed total sum of g, discrete convexity of Phi_e makes the balanced parent vector least expensive. Its entries cannot exceed Q_e. Thus the displayed G_e(D) is an upper bound; the increment formula follows from the positive discrete slope after the largest affordable q.

For attainment, choose all child profiles balanced at their optimum. Their minimum tuple cost is L_e (capped at T if necessary). Phi_e(t)=0 for t<=min(T,L_e), so q is at least that lower endpoint. Take the balanced parent profile g with sum G_e(D); its entries lie between min(T,L_e) and Q_e. Place exactly max(0,g(x)-sum_w p_w(y_w)) occurrences on tuple (x,y). Each count is <=h_e since g(x)<=L_e+h_e. Their sum is within budget. If g(x)<T, a minimizing child tuple attains equality after these placements; if g(x)=T every tuple's resulting capped cost is T. Hence the edge optimum is balanced and attained. The unary optimum is likewise balanced with sum min(a_v,d_v min(T,h_v)). Independently permute labels of these balanced contributions as in generation 56, using consecutive cyclic blocks for their remainder subsets. The combined vector is balanced before capping, so it remains balanced after capping, with exactly the displayed total M_v. Disjoint child subtrees ensure simultaneous realization. The argument includes zero caps, zero budgets and singleton domains, and proves the claim by induction.

The exact robust threshold capacity remains d_r - max{k : M_r(k)=kT} with k=0 permitted. Restricting the root domain to any prescribed k labels preserves uniform pointwise caps, budgets and all child domains; extending by zeros in the missing root tuples preserves them too. Thus the original restriction-extension argument is unchanged. If only the selected subset has a stronger uniform unary cap, we may still apply the restricted calculation to it for a sufficient guarantee. Other root labels need not satisfy that stronger cap. More general unequal caps are not claimed to obey this balanced recursion.

## 2. Strict conditional improvement on the existing 35-prime wheel

Use the exact period wheel and Catalan-support/Dirichlet reduction in generation 56 and generation 54 (f512ba12ddaee631b9120a5dbce68a1d88ca0471). Domains of units at 7,5,13,11 have sizes (6,4,12,10); unary budgets (4,3,5,4), support budgets (6,6,7), tree 7--5 with 13 and 11 children of 5. At T=3, the unrestricted totals for k=1,...,6 are (3,6,8,9,10,11). The old exact guarantee is four good root values; the old actual wheel exhibits two bad root labels.

Now require that the four singleton-7 prime atoms never share a hit at the same unit value of u mod 7 (absent atoms are allowed). This is a restriction on target residues, not asserted for arbitrary progressions. The new unary cap h_7=1 yields totals (3,5,7,9,10,11). Thus at least five of six root values extend to <=2 hits. Every prescribed pair of root values contains an extension under this condition. In fact the stronger unary cap need hold only on those two prescribed labels, because M_r(2)=5<6 for that restricted domain. This improves the previous guarantee for prescribed pairs, for which the unrestricted model has a realizable two-bad-label configuration.

Sharpness: assign the singleton-7 atoms at root values 1,2,3,4; singleton-5 atoms at hub 1,2,3. Assign four (5,7) atoms to all hub values with root 1. Assign four singleton-11 atoms at values 1..4 and six (5,11) atoms at hub 4 and leaf values 5..10. Set unused residues to zero (no hits for the restricted indices). At root 1 the best cost is 3, at roots 2,3,4 it is 2, at roots 5,6 it is 1. The verifier checks this and the cap for both parity multipliers using recurrence and fast doubling, exact periods and value injection; every used prime is verified by complete trial division. CRT realizes the listed target residues. The earlier reduction then supplies a positive Catalan term avoiding the at most two hit coordinates as required for coprimality and Dirichlet, giving infinitely many represented members in the qualifying progression. It does not represent every member.

## 3. Reproduction and limitations

Run node verify-capped.js. The independent direct-placement routine enumerates all allowed arrays of multiplicities for seven small trees (including capped hyperedges, nonuniform support-wise caps, zero caps, singleton domain, and mixed depth), comparing the exact optimum sum, attainable balanced profile and worst-case capacity for every tested budget vector. The two Fibonacci arithmetic paths independently check the predicates on all 2880 unit assignments for each parity. The code and output preserve the original wheel and prior references. This is a written proof and finite verification, not independent analytical review, Lean checking, a counterexample, or a proof of the universal theorem.
