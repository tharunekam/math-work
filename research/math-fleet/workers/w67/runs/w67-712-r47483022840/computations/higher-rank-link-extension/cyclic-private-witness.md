# Private clique witnesses and sharp simplex edit incidence in the all-rank cyclic construction

W67 generation 7, independent lower-construction strand. This is a structural obstruction to augmenting the strongest available cyclic lower construction, not a new density bound, upper bound on arbitrary families, or root proof. It uses the actual Missing and edges predicates of FleetHelpers/SidorenkoCover.lean, independently of the foreground finite and stationary upper-bound strands.

Let m=r-1>=2, q=k-1>m, let the q cyclic colour classes be nonempty finite sets V_c with sizes N_c, and let H contain the r-sets not satisfying the strict cyclic missing-prefix condition. For j mod q let W_j={j,...,j+m-1}. A missing edge E has size m+1 and some start j such that for every 1<=s<=m, the number of E vertices in the first s colours from j is >=s+1. At s=m every vertex of E is in W_j.

## 1. Private clique for every missing edge, all ranks

Extend E by choosing exactly one vertex in each colour outside W_j, obtaining T with |T|=m+1+q-m=q+1=k. We claim E is the unique missing r-set of T. Suppose F is missing in T, starting at j+d with 0<=d<q.

* If d>=m, the first colour contains exactly one vertex of T, violating the first strict prefix.
* If 0<d<m, the prefix of length m-d starting at j+d lies entirely in the original window, and contains at most (m+1)-(d+1)=m-d vertices of T, by E's strict prefix at d. This violates the required strict prefix of F. This argument does not use a wrapped interval.
* If d=0, the prefix of length m contains exactly the vertices E, hence F=E by its size.

The same argument with T=E shows its starting colour j is unique (outside colours then contain zero vertices). The canonical private witnesses T for E are pairwise distinct, and the number is exactly product_{c outside W_j} N_c. Private witnesses for distinct missing E are disjoint families of k-sets. This proves saturation for every k>r>2, including arbitrary unequal nonempty fibre sizes: adding even a single previously missing physical edge, while retaining all existing edges, creates a K_k^r. In particular refining the fibres and adding repeated-fibre patterns cannot improve this cyclic model by pure edge inclusion; deletions or different patterns are necessary.

## 2. Exact private witnesses for the simplex case k=r+1

Here q=r=m+1. There is only one extra vertex in T=E union {x}. If x is outside W_j, the previous proof applies. If x is in W_j, let y be a vertex of E having maximum offset h from j. Replace y by x. For a prefix of length s<=h, deleting y does not change the count. For h<s<m, all original E vertices were in that prefix, so even after deletion at least m>=s+1 remain. At s=m both y and x are inside, so the count remains m+1. Hence E-y+x is a different missing edge, and T is not private. This argument also works for an inside extra vertex at every rank and every q. In the simplex case there are therefore exactly N_{j-1} private witnesses of E, not just a lower bound.

## 3. Exact incidence at any old edge in the simplex case

For a present edge F, let f_c be its colour counts; sum f_c=q. A private (q+1)-set containing F has the form T=F union {x}, and its unique missing edge E must differ from F. By section 2 the unique outside colour c=j-1 contains exactly one vertex of T, which belongs to F (the new vertex x belongs to E). Thus f_c=1, and x must be in W_j. For s=1,...,m let B_s=sum_{i=0}^{s-1} f_{j+i}; B_m=m. Inserting x into the window increases any prefix by at most one. It is possible to produce a strict missing edge if and only if every B_s>=s and x is in the first t_j colours from j, where t_j=min{s>=1:B_s=s}. If some B_s<s, even adding one does not suffice. If all B_s>=s, adding within the earliest tight prefix makes every tight prefix strict and cannot damage a nontight prefix. Conversely inserting outside the earliest tight prefix fails there.

Call a start eligible when f_{j-1}=1 and B_s>=s for every 1<=s<=m. The exact number I(F) of private (q+1)-sets containing F is therefore

    I(F) = sum_{eligible j} sum_{i=0}^{t_j-1} (N_{j+i}-f_{j+i}).

Every counted choice gives a private witness by section 1. No witness is counted twice: its unique missing edge E has a unique start j and the sole vertex x of T minus F is uniquely determined.

For equal fibre sizes L>=1, the tight prefix B_{t_j}=t_j gives

    I(F) = (L-1) sum_{eligible j} t_j <= q(L-1).

To prove the inequality, take the zero-sum cyclic walk with increments f_c-1. Any eligible start j is at a global minimum of its cumulative walk: all prefixes up to m=q-1 are nonnegative, and the full prefix q has sum zero. The first return length t_j is exactly the cyclic distance to the next minimum. The consecutive-minimum arcs partition the q steps of the cycle, so the arcs from eligible starts are disjoint and their total length is at most q. Equality is attained by any transversal old edge (one vertex in each of the q colours), when every j is eligible and t_j=1. Consequently q(L-1) is the sharp maximum incidence among old edges. No estimate on the actual density outside the fixed construction is asserted.

## 4. Necessary edit budget, all ranks

Suppose H' is K_k^r-free, A=H' minus H is the set of inserted edges, and D=H minus H' is the set of removed edges. Each canonical private witness of an inserted E has all its other r-sets originally in H, so at least one of those edges must lie in D. Distinct inserted E have disjoint witness families. If I_can(F) counts canonical witnesses containing old F, then

    sum_{E in A} product_{c outside W_{start(E)}} N_c
       <= sum_{F in D} I_can(F).

An exact expression for I_can(F) is obtained by summing over each window W_j for which outside colour counts f_c are 0 or 1, with s=sum_{c outside W_j} f_c>=1. For each admissible missing-window pattern a=(a_0,...,a_{m-1}) of total r with a_i>=f_{j+i}, the contribution is

    (product_{i=0}^{m-1} choose(N_{j+i}-f_{j+i}, a_i-f_{j+i}))
      * (product_{c outside W_j, f_c=0} N_c).

Use zero for out-of-range binomial coefficients. The missing core has to contain the inside vertices of F, and the single outside choices are fixed wherever F already supplies one. This exhausts the canonical witnesses and has no double counting by uniqueness of the missing core and start. If all N_c=L, then each window contribution is at most choose(mL,s) L^(q-m-s) <= (m^s/s!) L^(q-m). Consequently

    |A| <= q max_{1<=s<=min(r,q-m)} (m^s/s!) |D|.

For the simplex the sharp incidence from section 3 yields the substantially better exact finite necessary condition

    L |A| <= r(L-1) |D|.

This is a counting obstruction, not a sufficient edit criterion or a claim that the constant is sharp for achievable edit budgets. It applies to arbitrary changes on the physical vertex set, including refinements and independently labelled repeated fibres. It identifies a mandatory deletion cost before any attempt to improve the cyclic lower bound via added patterns.

## 5. Executed exact regression

The companion JS exhausts canonical missing patterns for m=2,...,8 and verifies their private witnesses for q=m+1,...,m+4 by enumerating every suboccupancy with binomial multiplicity. It independently tests every simplex extra-colour position, the inside swap, and computes the incidence of every present simplex occupancy by adding one physical vertex and counting all missing subsets. It compares this direct count to the first-return formula and checks the sharp maximum at three clone sizes. Actual execution is in cyclic-private-witness-receipt.json. The proof above is general; the finite exact regression is not an official Lean verdict. The registered root remains IN_PROGRESS.
