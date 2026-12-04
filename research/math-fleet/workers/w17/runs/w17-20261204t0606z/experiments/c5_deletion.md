# Sparse halves after deleting mass at most 1/300 to a C5-homomorphic support

**Status.** This is a mathematical proof and an independently replayable finite coefficient check. It is not a Lean receipt and does not settle the unrestricted Vega H1 target.

## Statement and conventions

Let a finite loopless undirected triangle-free graph have nonnegative vertex weights of total one. Suppose every independent set has mass at most 2/5. Suppose a set B of total mass e<=1/300 can be removed so that the induced graph on G=V\B admits a graph homomorphism to C5. Then there is a fractional half f, 0<=f(v)<=w(v), sum f=1/2, with ordered energy Q(f)=2*sum_{unordered edges uv} f(u)f(v)<=1/25. The previously verified one-pivot rounding theorem can convert this fractional half to an upstream mask/pivot without increasing its energy. The proof works for any such graph; for Vega it can be tested on 175 maximal C5-homomorphic induced supports.

All edge masses below use unordered edges and are sums of w(u)w(v). Factors of two occur in the final sampling coefficients, so ordered energy is preserved throughout.

## Step 1: masses of the original good classes

Partition G into the five fibers G_i of a C5-homomorphism, with cyclic indices in Z/5Z, and put y_i=w(G_i). Edges between good vertices can only join consecutive classes. Thus G_i union G_(i+2) is independent, y_i+y_(i+2)<=2/5, and sum y_i=1-e.

Let t_i=2/5-y_i-y_(i+2). Then t_i>=0, sum t_i=2e, and
    y_i=1/5-e+t_(i+1)+t_(i+2).
Consequently 1/5-e<=y_i<=1/5+e. In particular every good class has mass at least 59/300.

For each good class pair (G_i,G_(i+1)), let M_i be the mass of its missing edges, namely the sum over all pairs with one endpoint in each class that are not edges. Set M=sum_i M_i. These five unordered class pairs are distinct.

## Step 2: assign bad vertices and bound their conflicts with good vertices

For each v in B independently, write n_i=w(N(v) intersect G_i). By triangle-freeness, any two neighbors of v are nonadjacent. In particular, for every i,
    n_i*n_(i+1) <= M_i.
This holds even if some n_i vanishes or classes contain zero weights.

Choose a class x with maximum n_x. Among the two classes at cyclic distance two from x, choose y with the larger n_y, breaking all ties arbitrarily. Let z be the other distance-two class. Classes x and y are nonconsecutive and hence are exactly the two neighbors in C5 of one type g(v). Assign v to this type g(v). In the resulting complete C5 template, x and y are the two legal good-neighbor classes for v. Define
    l_v=(y_x-n_x)+(y_y-n_y),
    H_v=n_(x-1)+n_(x+1)+n_z.
Here y_x,y_y denote good class masses indexed by x,y, not indices themselves. Thus l_v is missing legal bad-good edge mass per unit of w(v), and H_v is actual illegal bad-good edge mass per unit. We prove
    H_v <=54M + (4/25)l_v.
Put h=1/54. There are three cases.

1. If n_x<h, all n_j<h. Thus H_v<=3h and l_v>=2(59/300-h). The exact inequality 3h<=(4/25)*2(59/300-h) gives the bound.

2. If n_x>=h but n_y<h, first use n_x(n_(x-1)+n_(x+1))<=M_(x-1)+M_x to bound the first two illegal masses by 54*(M_(x-1)+M_x). Also n_z<=n_y<h, whereas l_v>=y_y-n_y>=59/300-h. Since h<=(4/25)(59/300-h), this gives H_v<=54M+(4/25)l_v.

3. If n_x>=h and n_y>=h, charge the first two illegal masses as in case 2. The classes y,z are consecutive (they are the two distance-two neighbors of x), so n_y*n_z<=M_{yz}, the missing mass of their class pair. Thus n_z<=54M_{yz}. The pairs (x-1,x), (x,x+1), and (y,z) are three distinct adjacent good-class pairs, so the three charges total at most 54M. This proves the inequality including all ties.

Set L=sum_{v in B} w(v)l_v. Then actual illegal bad-good edge mass is at most 54eM+(4/25)L.

## Step 3: illegal bad-bad edges are paid for by missing legal bad-good edges

For any illegal bad-bad edge uv, the assigned types g(u),g(v) are equal or at distance two in C5. Their legal neighbor-type sets intersect: there is a good class G_j that both u and v are allowed to meet. Since uv is an edge of a triangle-free graph, their actual neighbor sets inside G_j are disjoint. Hence n_{u,j}+n_{v,j}<=y_j, and
    l_u+l_v >= 2y_j-n_{u,j}-n_{v,j} >= y_j >=59/300.
Multiplying by w(u)w(v) and summing unordered illegal bad-bad edges shows that their total mass U satisfies
    (59/300)U <= sum_{uv illegal in B} w(u)w(v)(l_u+l_v)
       = sum_{v in B} w(v)l_v * sum_{u in B:uv illegal edge}w(u)
       <= eL.
Since e<=1/300, U<=L/59. There are no illegal good-good edges by the homomorphism. Thus total actual illegal edge mass I obeys
    I <= 54eM + (4/25+1/59)L <= (9/50)(M+L),
using 54/300=9/50 and 4/25+1/59<=9/50. Meanwhile M+L is a lower bound on the total missing legal edge mass of the new template: M consists of missing good-good pairs; L consists of missing good-bad pairs; these are disjoint and legal. Missing legal bad-bad edges, if any, only help.

## Step 4: ten balanced halves on the reassigned classes

Let X_i be the mass of good class i together with all bad vertices assigned to i. Thus X_i=y_i+e_i, e_i>=0, sum e_i=e, sum X_i=1. The individual and pair bounds are
    1/5-e <= X_i <= 1/5+2e,
    2/5-2e <= X_i+X_(i+2) <= 2/5+e.
The lower pair bound uses y_i>=1/5-e, and the upper uses y_i+y_(i+2)<=2/5 plus e_i+e_(i+2)<=e. No independence of the reassigned whole classes is assumed.

For each i choose full classes i and i+2, and either pivot class p=i+3 or p=i+4. Place full weight on the two full classes and fraction lambda=(1/2-X_i-X_(i+2))/X_p on every vertex in the pivot class, zero elsewhere. This definition imposes no literal mass requirement. Its mass is 1/2. Simultaneously for all ten witnesses,
    29/300 <= r=1/2-X_i-X_(i+2) <=32/300,
    59/300 <= X_p <=62/300,
and consequently 9/20<=29/62<=lambda<=32/59<=3/5. Every witness is feasible even if the original literal cycle vertices, if any, have negligible or zero mass.

In the ideal complete C5 blow-up on the reassigned classes, only the pivot and one of the two full classes are adjacent. The two choices of pivot have different adjacent full endpoints. With S_i=X_i+X_(i+2), the average ordered energy across all ten ideal witnesses is
    (1/5) sum_i (1/2-S_i)S_i
       = 1/25 - (1/5)sum_i (S_i-2/5)^2 <=1/25,
using sum_i S_i=2. This identity needs no restriction S_i<=2/5 after reassignment.

## Step 5: transfer the ideal average to the actual graph

For an unordered pair uv of vertices, let its sample coefficient be the average of 2*a_k(u)*a_k(v) across the ten choices, where a_k is 1, lambda_k, or 0 according to its type. This coefficient multiplies w(u)w(v).

* If their assigned types are adjacent (a legal pair), they are never both full. They occur in two full/pivot choices, so their coefficient is at least (2/10)*2*(9/20)=9/50.
* If their types are equal, they occur in four full/full choices and two pivot/pivot choices. Their coefficient is at most (2/10)(4+2*(3/5)^2)<=1.
* If their types differ by two, they occur in two full/full and two full/pivot choices, giving at most (2/10)(2+2*(3/5))<=1.

The ideal template contains every legal pair and no illegal pair. Therefore
    mean Q_actual <= mean Q_ideal -(9/50)*(missing legal mass)+I
                  <= 1/25 -(9/50)(M+L)+(9/50)(M+L)
                  <= 1/25.
Some one of the ten feasible fractional halves attains at most its mean. This completes the proof.

## Replay for the literal Vega graph

The accompanying JavaScript verifies the rational inequalities by BigInt cross multiplication and enumerates all 25 ordered type pairs plus each allowed/illegal charge configuration. It also classifies all 65,536 induced vertex subsets of Vega. It tests maps to C5 by exact five-color backtracking, enforcing C5 adjacency for each assigned input edge; a first color 0 is without loss by cyclic symmetry. Masks are inspected in decreasing cardinality and any subset of a previously admitted maximal support is automatically admitted. Each returned maximal coloring is rechecked edge-by-edge. Results: 55,865 C5-homomorphic masks (including the empty mask), 175 inclusion-maximal supports, 9,846 CSP calls, and 265,155 visited CSP nodes. For any Vega weight it suffices to check the 175 deletion masses. Completeness of this search is useful for finding certificates; the theorem itself requires only one supplied C5 map and no assertion that a particular coloring is maximal.
