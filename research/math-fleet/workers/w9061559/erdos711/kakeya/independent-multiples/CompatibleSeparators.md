# Compatible balanced separators remove the global phase-diversity loss

Worker w9061559, 2026-12-07. Written conditional transfer; exact finite combinatorial replay; not Lean or stock acceptance. The analytic inputs below are the prior written local bounds, not a new certification of those bounds.

## 1. A graph sandwich and its separator property

Let the distinct directions d in a finite family have integer rows S_d of L consecutive terms, independently placed, and write U for their union. A simple graph H on the rows is admissible if (i) any two rows with a common site are adjacent, and (ii) each adjacent pair satisfies a_d = a_e modulo gcd(d,e), where a_d is its first site. Such graphs always exist (the actual intersection graph is one), but need not have the following property.

Say H has the q-compatible-separator property if every nonempty induced subgraph on v vertices has a nonempty separator Z, partitionable into at most q cliques of H, such that each connected component after deleting Z has at most v/2 vertices. We use a fixed q independent of n. All subsets inherit the property. In particular, a graph represented by intersections of connected nonempty subtrees of a finite tree has this property with q=1: assign every row to one node of its subtree and choose a weighted centroid of the tree (each component after deleting the centroid has at most half the assigned weight). A weighted centroid exists by repeatedly moving into a component with more than half the weight, which cannot return across the traversed edge. The rows whose subtrees contain the centroid form a clique. Each other subtree lies wholly in one component, so the corresponding row graph components are balanced. If the centroid clique is empty, the graph is already split into balanced components; add any row as separator. This covers chordal graphs via their usual subtree representation, but the explicit separator property alone suffices, including some nonchordal graphs.

By generalized CRT, every clique of H has a common integer shift t with t = a_d modulo d for all its directions: for each prime choose the congruence of the maximal prime power among the rows, which agrees with all smaller ones by pairwise compatibility, then combine the distinct prime powers. Subtract t from every row of this clique. This is a family of separately placed genuine multiples, with the same size of union and no restriction on the sign of starts.

## 2. Abstract separator transfer

Suppose for all compatible subfamilies C in a fixed period bin, writing r=|C|, s_C=|union S_d| over C, and sigma=max(1,s_C/r), we have

    L <= c sigma W(r),

where W is nondecreasing in r>=1, and all constants/parameters are uniform over these subfamilies and their starts. Let m be the number of rows in the bin, s=|U|, and M>=m a real upper bound. Define

    B(M)=sum_{i>=0, M/2^i>=1} W(M/2^i).

If H has the q-compatible-separator property, then for L>c W(M),

    m <= (c q s/L) B(M).                                      (T)

Proof: recursively remove the balanced separator, partitioning it into at most q nonempty cliques; recurse in the remaining components. Each row is assigned to exactly one clique. At depth i all components have at most M/2^i rows. Distinct components at the same depth have no H edges, including components with different parents: their unions of sites are disjoint by (i). Within each component each assigned clique has at most the component's site count, so the sum of its at most q clique union sizes is at most q times that count. Summing over all components at that depth gives at most q s. Since L>c W(M), sigma>1 in every nonempty clique, so r <= c s_C W(r)/L. Sum this inequality at each depth using monotonicity and then sum over depths. This gives (T). In particular the same uniform inequality holds for every Hall subfamily; no loss proportional to the number of components or global phase labels appears.

## 3. Density-sensitive endpoint application

Analytic inputs: PrimeScaleForIndependentBlocks.md at immutable worker commit 3503e83885b925eafdf4550a47e027a6c13dace5, equations (1) and (3), with nu=0 and C0=1, and its small-period estimate. We use precisely the bin definitions and range X^(3/10)<=L<=X^(2/5) there. For dyadic direction band X/2<d<=X, choose the same fixed small kappa and Y=X^kappa; assign d to the dyadic prime bin [P,2P) of its largest prime factor <=Y, or the rough group. The respective sieve envelopes have sizes bounded by M comparable to X log(2P)/log(2X) or X/log(2X). For a compatible subfamily, its common CRT shift makes the marked-prime phase singleton. Thus (1) with delta=1/6 and (3) give

    W_rough(r) = M^(1/3) (r/M)^(1/6),
    W_P(r) = M^(1/3) min((r/M)^(1/6), P^(-1/18)).

Indeed (3) gives L^3 <= C sigma^3 M (r/M)^(1/2), and (1) supplies the second cap. The bounded alpha L alternative in the earlier proof is L=O(sigma), absorbed because M^(1/6) r^(1/6)>=1 and M P^(-1/6)>=1 for sufficiently large X. Fixed bounded X can be handled separately. These bounds depend on the original union size, not the folded support, which is essential for disjointness in (T).

For the rough group, B(M)<= M^(1/3)/(1-2^(-1/6)). For a marked bin,

    B(M) <= M^(1/3) sum_{i>=0} min(2^(-i/6), P^(-1/18))
         <= C M^(1/3) (1+log(2P)) P^(-1/18).                   (B)

To see the last inequality, split at i=ceil(log_2(P)/3). Before that index every summand is at most P^(-1/18), and after it the geometric tail is bounded by a constant times P^(-1/18). In particular summing over dyadic P gives O((X/log(2X))^(1/3)), since the extra polynomial in log(2P) is dominated by P^(-1/18).

Now let k >= C_q (n/log(2n))^(1/3). Choose an even L comparable to C_q (n/log(2n))^(1/3), truncate every row to L consecutive sites, and suppose a Hall subfamily has m>s sites. Assume in each high dyadic direction band and designated prime bin (and rough group) there is an admissible graph H with the q-compatible-separator property on the rows. It suffices to assume this for the original rows, since their graph still contains all intersection edges after truncation, its compatibility conditions are unchanged, and restriction to a Hall subfamily retains the separator property. The unrestricted small-period estimate from the input manuscript makes the contribution of d<=n/(log n)^4 equal to o(s); it does not need the graph hypothesis. For the other bands the required L-range holds for sufficiently large n. Apply (T) separately in each bin, always using s as an upper bound for the union. The sum of B(M) over bins and bands is O((n/log(2n))^(1/3)). Increasing C_q ensures the high-period row count is at most s/2 and L>c W(M) everywhere. The low-period row count is o(s). This contradicts m>s, and Hall gives distinct representatives on the original integer sites.

Consequently the independent-multiples logarithmic endpoint extends, conditionally on the cited written local estimates, to arbitrary-phase families with these hereditary graph separators, without any bound on the number of global residue labels or on the fractional chromatic number of the incompatibility graph. For example disjoint compatible cliques with independently chosen common shifts can have arbitrarily large pairwise phase conflicts across the cliques (choose distinct residues modulo a shared prime); their admissible graph still has q=1. More generally separators may overlap in sites with their descendants, and (T) handles exactly this without assuming all cliques have disjoint support.

For a single medium-prime bin P>=X^alpha, fixed alpha>0 in the allowed small-kappa range, (B) shows that a sufficient length within the L-range is O_q(M^(1/3)(1+log(2P))P^(-1/18)). This gives an arbitrary-phase structured polynomial saving of any fixed exponent less than alpha/18 in length relative to X^(1/3), and the same saving in the exponent 4/3 for intervals in that band. The constants and the required X-range depend on alpha and the chosen smaller saving. This is a subclass result, not an exponent improvement for all periods.

## 4. Restricted cyclic j=3 statement

Take a modulus p>max(n,n(n-1)). Suppose the actual intersection graph of the chosen cyclic rows, restricted to each high period bin, has the q-compatible-separator property (e.g. has a subtree representation). If Hall fails, a violating subfamily has at most n-1 occupied residues. FiniteModulus.md gives a simultaneous lift across an empty gap longer than n. All chosen terms become ordinary integer progressions with precisely the same intersections; a shared site guarantees integer CRT compatibility. The preceding integer theorem applied to the lifted family rules out the failure. This uses the graph condition only, not any assumed compatibility of residues before the cut. Thus on this restricted class, b=1 and even k of order (n/log(2n))^(1/3) satisfy (nk+1)^3<=n^4 for all sufficiently large n. No claim is made for arbitrary cyclic graphs.

## 5. Scope of the replay

The companion checker exhaustively tests induced-subgraph separators for small actual progression families, constructs and checks CRT shifts for every selected clique, checks levelwise disjointness and exact integer-weight versions of (T), and tests an independent tree-interval graph construction with arbitrary separated starts. Its negative controls include an induced 5-cycle without a balanced clique separator, an omitted real intersection edge, and an incompatible added edge. These finite checks certify the graph decomposition and exact counting identities on the tested inputs only; they do not prove the asymptotic sieve/Fourier inputs. No complete Lean proof, stock verdict, external priority assertion, or resolution of unrestricted H2 or the prize is claimed.
