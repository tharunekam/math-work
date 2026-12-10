# Rank-two completion defects are impossible at odd squares D>=9

Continuation of odd_square_completion_defect.md (G23). This strengthens the actual-graph necessary condition from rank(E_C)>=2 to rank(E_C)>=3 for D>=9, and hence to nullity at least three of the actual high-to-low adjacency block X. No root or full saturated-case nonexistence claim.

Use D=2a+1 and the notation of that proof. Assume rank(E_C)=2. Pick i,j with E_ij!=0. The two corresponding columns are independent since the principal 2-by-2 minor is invertible. Every entry therefore satisfies

    E_uv E_ij = E_ui E_jv + E_uj E_iv.

Taking u=v and using symmetry and the hollow diagonal shows E_ui E_uj=0. A nonzero row has exactly one of these two entries nonzero. Thus the supported rows split into two parts I,J, with all entries within a part zero and every cross entry nonzero. The cross block has rank one. Split each part further according to the sign of its nonzero basis coefficient, relabeling signs if necessary so that positive entries join I+ to J+ and I- to J-, and negatives join opposite signs. Both signs occur in each part, since every nonzero row is balanced.

All negative entries are -1. For any choice of one vertex from each sign group, the rank-one cross determinant says that the product of the two positive entries is the product of the two negative entries, namely 1. Positive integral entries must both be 1. Therefore every cross entry is +/-1, and row balance forces |I+|=|I-|=x and |J+|=|J-|=y. The actual high-neighbor covering lemma of odd_square_completion_defect.md implies x,y>=a. This alone strengthens rank-two support to |Z|=2(x+y)>=4a.

Now use the two M-leave labels attached to each C vertex. Within I (and within J) all pairs of distinct vertices have E_ij=0. Their two-element label sets must be distinct, since identical labels would give R^TR entry 2 and L entry at most 1. Every cross pair between I+ and J+ has positive E, so its label sets intersect.

The following elementary cross-intersection fact is useful. Suppose two families P,Q of DISTINCT two-element sets each have size at least four, and every P member meets every Q member. Then every member of both families contains a common label b.

Indeed, if P contains disjoint pairs {u,v},{w,z}, every Q member must be one of the four cross pairs. Since |Q|>=4, it contains all four. A two-element set intersecting all four cross pairs must be {u,v} or {w,z}, so |P|<=2, contradiction. Thus P is pairwise intersecting. Choose two distinct members {b,u},{b,v}; any member not containing b must be {u,v}. If that third member occurs, any set meeting all three is one of these three, contradicting |P|>=4. Thus P is a star with at least four distinct leaves. Any two-element set meeting every member of P must contain b (otherwise it contains all four distinct leaves). This proves the fact. In the disjoint-pair step, the claim about hitting all four cross pairs follows directly: a set omitting one of u,v must contain both w,z to hit that omitted vertex's two cross pairs; if it omits neither it is {u,v}.

For a>=4 (D>=9), apply the fact to the labels on I+ and J+. A common middle label then occurs on at least x+y>=2a distinct low vertices. But its entire leave degree is D-2=2a-1. Contradiction.

Thus in every actual saturated high-mean witness at odd D>=9, rank(E_C)>=3 and rank(X)<=|C|-3. The result needs the actual two-label incidence and the exact label row capacity, not merely a positive semidefinite Gram relaxation. For D=7 the triangle families of three distinct pairs show why the abstract cross-intersection fact cannot be extended directly to size three. No full D=7 graph is asserted.

Additional geometry in the rank-two hypothetical case: for every high row of X, the equation X E_C=0 balances the number of its neighbors in I+ and I-, and in J+ and J-. A high row touching both I and J would therefore contain a negative cross pair, which is a zero-codegree leave pair and cannot share that high neighbor. Hence each high row touching Z meets exactly one side. This extra property is not needed for the D>=9 contradiction.
