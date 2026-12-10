# Exact truncated-cost profiles for incidence forests

W39 generation 55. Extends the generation 54 fixed-cap and adaptive mean-cost bounds (f512ba12ddaee631b9120a5dbce68a1d88ca0471). Written argument and exact computational regression; not an independent analytical review, Lean proof, or full solution.

## 1. Exact robust profile recursion

Use the multiset forbidden-full-tuple model of generation 54: finite nonempty domains, unary occurrence budgets a_v, support occurrence budgets b_e, and an acyclic bipartite incidence graph. Orient each component away from a root variable. Count occurrences with multiplicity; all budgets are upper bounds, not required equalities. Fix an integer truncation T>=1. For each variable v and value x define f_v(x) to be the minimum number of hits in its descendant subtree conditioned on x. Store its sorted profile of min(T,f_v(x)) over the domain. The following recursion gives exactly all attainable profiles under the given budgets in the abstract full-tuple multiset model.

For a child support e of parent v, choose one attainable profile p_w for each of its child variables w. For a tuple y of child values put c(y)=sum_w p_w(y_w). Define

    Phi_e(t) = sum_y max(0,t-c(y)),     0<=t<=T,
    l_e = min(T,min_y c(y)).

A labelled vector g of truncated edge-plus-descendant costs, one entry per parent value x, is attainable for those child profiles if and only if

    l_e <= g(x) <= T for every x,
    sum_x Phi_e(g(x)) <= b_e.

Necessity: let h(x,y) be the multiplicity of the full support tuple. The cost to enforce minimum at least g(x) requires h(x,y)>=max(0,g(x)-c(y)) for each y. If a child cost was truncated then its untruncated value is at least T, making this deficit zero; otherwise the true sum is c(y). Distinct parent values and child tuples consume disjoint occurrences. No nonnegative h can make the minimum less than l_e.

Sufficiency: choose h(x,y)=max(0,g(x)-c(y)). If g(x)<T there exists a tuple with c(y)<=g(x)<T and no truncated child, and its total cost is exactly g(x); every other tuple costs at least g(x). If g(x)=T every tuple costs at least T. Thus the capped minimum is exactly g(x). This uses no more than the budget. The child subtrees are disjoint, so their chosen profiles are simultaneously realizable. Sorting a child profile loses no information: its domain labels may be permuted independently, and the support budget concerns arbitrary tuples.

At v enumerate unary labelled vectors of nonnegative integers with sum <=a_v (or their capped versions); for each child support independently enumerate all g vectors allowed by some combination of attainable child profiles as above. Add the unary and edge vectors coordinatewise, truncate at T and sort. The resulting set is exactly the set of attainable capped profiles of v. Induction proves both inclusions: every configuration gives one of these vectors, and disjoint child subtrees and independent support budgets realize every combination. At a leaf the rule is simply the unary profile rule. The recursion is finite and valid for arbitrary domain sizes, support arity and tree depth; enumeration can be expensive. It is an exact worst-case certificate, not a claim of computational efficiency or novelty of general tree constraint programming.

The minimum over profiles of the number of entries <=t (0<=t<T) is the sharp robust capacity for threshold t. In particular, if there are at least k such values in a d-element root domain, every prescribed subset of more than d-k root values contains a value extendable at cost <=t. This retains information that can be lost by using only a first moment or a fixed allocation of group caps.

## 2. Strict abstract improvement

Take a pair with root domain size 4, child size 6, root unary budget 0, child unary budget 4, edge budget 16, T=3. To force min cost >=2 at all four root values would require edge budget at least 4*(2*6-4)=32, since sum of the six child unary costs is at most 4. Conversely choose child unary costs (0,0,1,1,1,1), put one occurrence on each tuple with either zero-cost child at all four root values, and obtain min cost exactly 1 using 8 of the available edge occurrences. Hence the exact robust minimum upper bound is 1. The generation 54 adaptive mean criterion, optimizing its single child threshold, gives 2: t=0 gives floor(16/(4*2))=2, t=1 gives 1+floor(16/(4*4))=2, and t>=2 cannot give less. This strict comparison is against that specified criterion, not all possible inequalities.

## 3. Fibonacci progression application with a retained root constraint

Use the period reduction and two-coordinate Catalan support result from generation 54 and earlier W39 work, without changing the original theorem. Select the 24-prime subwheel of its 26-prime example specified in verify-profiles.js (omit hub unary p=61 and pair atom p=37928281). For m=2 or 6 and u=1 mod 12 a unit at 5,7,13, the domains have sizes (4,6,12). The unary budgets are (3,4,5); the 5--7 and 5--13 pair budgets are (6,6). The exact recurrence computes 19 distinct sorted root profiles at truncation 3, all with at least three entries <=2. Sharpness is attained by a configured wheel with root minima (3,0,0,0), so the robust capacity is exactly 3. The earlier mean method optimized over child thresholds yields A=3+floor(6/2)+floor(6/7)=6, certifying only 4-floor(6/3)=2 values at cost <=2. All 21 fixed-cap allocations of total at most 2 have robust capacity at most 2 by the earlier recurrence. The finite profile certificate therefore strictly improves these two earlier criteria for this family.

For every target residue choice on this wheel, and either parity, any prescribed subset of two of the four nonzero u mod 5 values contains an extendable u with at most two hit primes. By the already established Catalan-support/Dirichlet reduction, this gives infinitely many represented progression members with the auxiliary index restriction. In particular, the result can absorb restrictions deleting up to two root values while keeping the two-hit budget. It does not assert every member is represented, or establish the conjecture for unrestricted wheels. The constructed sharpness example concentrates multiple constraints on the same cell, and is not asserted nonredundant. All 24 primes, exact matrix periods, cell injectivity and nonzero residues were verified for both parity multipliers by recurrence and independent modular doubling on every unit assignment.

## 4. Reproduction and limitations

Run node verify-profiles.js. The same program was executed in a JavaScript runtime before commitment, with its exact returned object archived as result.json. Independent direct enumeration of complete multiset placements (not the recurrence) compares the full sets of possible profiles, for a binary pair, three-variable star, three-variable hyperedge and four-variable path. The program also certifies the strict examples and exact Fibonacci predicate inventories. The full 24-prime result concerns arbitrary residues by the abstract proof, not merely the single example. It is not yet Lean-formalized or independently analytically reviewed. No full-target proof or counterexample, and no upstream filing.
