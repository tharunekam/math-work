# Exceptional direction tolerance and exact polar-rank distribution

This strengthens the deterministic consequence of RESEARCH.md. In particular one unusually bad direction is NOT enough for a quadratic template to evade the switched clique obstruction. This addendum is analytic; exact finite polar-rank cases are independently audited in audit.cjs.

## 1. Tolerating a sparse exceptional direction set

For any deterministic alternating B on exterior^2 F2^m define D_s and kernels K_a as in RESEARCH.md. For eta>0 let

    F={s != 0 : D_s > eta^4},   f=|F|.

Use the Cayley graph on V in which a,b are adjacent iff a+b in F. On its nonedges (distinct a,b) cut(K_a K_b)<=eta. A nonempty even subset of anchors has a good mask provided its sum is nonzero and outside F.

In the Gram packing argument of Section 3, for any fixed product K_T and arbitrary G, let L be the list of bad new anchors with cut(G K_T K_a)>epsilon. The induced Cayley graph on L has maximum degree <=f. A greedy independent set has size >=|L|/(f+1), because each selected vertex removes at most f+1. Apply the Gram argument to this independent set, obtaining

    |L| <= (f+1)/(epsilon^2-eta).

One may replace f+1 here by any valid chromatic number bound for the induced Cayley graph, but the simple cardinality form is sufficient.

Maintain the extra invariant that every nonempty even subset of the chosen affine-independent anchors has sum outside F. To choose a new a, additionally exclude each a with a+sum(T) in F for an odd subset T of old anchors; there are at most 2^t f such candidates. All preexisting even masks remain good and all new nonempty even masks have a nonzero sum outside F. Thus the cut estimate for J_A remains unchanged. The odd-mask exclusion bound grows by f+1 via the preceding packing lemma. The sufficient greedy condition becomes

    2 epsilon N^2/(p|U|) + 2^t + 2^t f
        + 2^t(f+1)/(epsilon^2-eta) < |U|,         p=2^-t.

The same candidate lower bound |U_t|>=|X|2^(-t(t+1)/2) follows. Suppose |X|>=N^(1-beta), eta=N^-gamma, f<=N^(1-delta) where 0<delta<=1 and gamma>0 are constants. Choose alpha>0 and c>0 satisfying

    2 beta+c^2 < alpha < gamma/2,
    beta+c^2/2+2 alpha < delta.

Take epsilon=N^-alpha and t<=c sqrt(m). The first term divided by |U| is N^(2beta+c^2-alpha+o(1)); the affine-span term is N^(-1+beta+c^2/2+o(1)); the bad-even term is N^(-delta+beta+c^2/2+o(1)); the bad-odd term is N^(-delta+beta+c^2/2+2alpha+o(1)). All vanish, using eta=o(epsilon^2). The same conclusion holds for BOTH colors under every arbitrary switch and every Q with this polar B. In the full space beta=0 it suffices that

    c^2 < min(gamma/2, 2 delta/5).

Indeed choose alpha just above c^2 to meet the two strict inequalities.

In particular, for any constants lambda>0 and delta>0, if at most N^(1-delta) nonzero directions have D_s>N^-lambda, the template cannot beat the quadratic-exponent Ramsey scale: use gamma=lambda/4 and a sufficiently small c. Equivalently, on any purported avoiding sequence with maximum monochromatic size o(sqrt(m)), for every fixed lambda>0 the number of directions with D_s>N^-lambda must be N^(1-o(1)). This means exponential-scale abundance, not necessarily positive density. This replaces the much weaker single-direction condition of RESEARCH.md.

For fixed s and u, the equations Lx=Ly=0 are linear in v (their coefficients depend linearly on u). Write r(s,u) for the rank of the map v->(Lx,Ly) into V* x V*. Then the exact identity

    D_s = E_u 2^(-r(s,u))

holds. If D_s>N^-lambda, the set of u with r(s,u)<=2 lambda m has density at least N^-lambda-N^-2lambda (because all other summands are at most N^-2lambda). Consequently a successful counterexample in the quadratic regime would force, for each arbitrarily small fixed lambda, almost full exponential numbers of s with almost full exponential numbers of u for which this particular polar pencil has rank <=2 lambda m. The obstruction reduces the remaining arbitrary-switch problem to a structural inverse theorem for these low-rank pencils. It is not such an inverse theorem.

## 2. Exact rank of the random-polar constraints for fixed s,u,v

For uniform alternating B, let R(s,u,v) be the rank of the equations in B for Lx=Ly=0, as distinct from r(s,u) which is rank in v for FIXED B. For s!=0 the exact classification is:

* u=0 or v=0 or u=v=s: R=0.
* u=v not in {0,s}, or u=s and v not in {0,s}, or v=s and u not in {0,s}: R=m-2.
* u+v=s with u,v outside {0,s}: R=2(m-2).
* s,u,v independent: R=2m-3.

Proof. These exhaust the binary dependence cases. If either increment is zero the mixed derivative vanishes, and if u=v=s all four terms vanish. For u=v independent of s, Lx(x)=B(x wedge u,s wedge u), Ly(y)=B(u wedge y,s wedge u). For u=s independent of v, Lx(x)=B(s wedge v,s wedge x), Ly=0; the case v=s is symmetric. On the two-dimensional span all coefficients vanish, while each complementary basis direction introduces one distinct free polar entry, so the rank is exactly m-2. If s=u+v with u,v independent, cancellation reduces the forms to Lx(x)=B(u wedge v,u wedge x), Ly(y)=B(u wedge v,v wedge y). Both vanish on span(u,v); each complementary basis vector introduces two distinct free entries. Hence rank 2(m-2).

If s,u,v are independent, the 2(m-3) equations from complementary basis vectors are independent by Section 2 of RESEARCH.md. The six evaluations on s,u,v reduce to exactly the three equations

    B(s wedge v,s wedge u)=0,
    B(u wedge v,s wedge v)=0,
    B(u wedge v,s wedge u)=0.

Indeed Lx(s)=Ly(s) is the first, Lx(u)=Ly(v)=0, Lx(v) is the second, and Ly(u) the third. These three independent entries do not occur in any complementary equation, all of which involve an exterior pair containing a complementary basis vector. The evaluated forms are linear, so there are no further equations beyond the basis evaluations. This gives rank 2m-3 exactly. Basis-change invariance justifies using arbitrary s,u,v instead of coordinate vectors.

The counts of ordered pairs (u,v) of these four types are respectively 2N, 3(N-2), N-2, (N-2)(N-4) for m>=2. The first is 2N-1 zero-increment pairs and one extra equal pair, the second consists of three disjoint cases of size N-2, the third is determined by any u outside {0,s}, and the fourth is the complement. The exact expectation is therefore

    E_B D_s = [2N+3(N-2)*2^(-(m-2))+(N-2)*2^(-2(m-2))
                 +(N-2)(N-4)*2^(-(2m-3))]/N^2.

In particular the unavoidable zero-rank pairs contribute 2/N exactly. The rest have expectation O(N^-2), giving a slightly sharper uniform Markov bound than the independent-pair-only proof. The finite audit tests all ordered triples (s,u,v) for dimensions 2 through 4 and 400 deterministic sampled triples in each dimension 5 through 8, verifying the exact rank of all four cases by bitset Gaussian elimination. No extrapolation from finite tests is used in the proof.

No priority claim; the Gram argument and the elementary rank tests do not by themselves complete Erdős 161(i). The owner must integrate and independently review the analytic argument before relying on it.
