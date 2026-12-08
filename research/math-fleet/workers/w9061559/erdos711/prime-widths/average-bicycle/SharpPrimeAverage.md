# Sharp shift-average prime matching and rainbow bicycle capacity

Written mathematics and exact finite audit; no Lean/stock verdict. This addresses the pure-prime side of the Erdős 711 transfer and is not an upper bound on its worst-case width.

## 1. Main theorem

Let P(n) be the product of the primes <=n. For a uniform residue a modulo P(n), write W_P(n,a) for the least number of consecutive slots [a,a+H) containing distinct multiples for all primes <=n. Then

    W_P(n,a)/n -> 2 in probability,
    E W_P(n,a) = (2+o(1)) n.

In fact E W_P(n,a) <= 2n+O(n^(5/6)/(log n)^(1/6)) using only the elementary worst-case prime bound and the prime number theorem. Using the already recorded written prime-endpoint worst-case estimate O(n^(4/3)/(log n)^(1/3)), the upper error improves to O(n^(7/9)/(log n)^(1/9)). These are one-sided upper errors, not two-sided asymptotic error terms.

The proof is equally valid for independent uniform residue labels modulo each prime, in a common slot interval. The CRT makes these exactly the uniform-shift distribution. No claim of historical priority is made.

## 2. A two-hit graph and its exact obstruction

For a set Q of odd primes in [Y,X], choose independent uniform first-hit offsets U_p in {0,...,p-1}. In H>=2X integer slots [0,H), retain only the first two hits, the pair (U_p,U_p+p). Regard each pair as an undirected edge labelled by p in a graph on the slots. This is a simple graph because a pair's difference determines its prime. It is bipartite by parity.

The pairs admit distinct representatives exactly when each connected component has at most as many edges as vertices. In one direction, a component with e>v violates Hall. In the other, a connected component with e<=v is a tree or has precisely one cycle (including the isolated-vertex case). For a tree, root it and assign each edge to its child. For a unicyclic graph, assign cycle edges to successive vertices around the cycle and root every attached tree at its cycle vertex. The resulting assignments are injective.

A component with e>v contains a connected subgraph with e=v+1 and minimum degree at least two: take a spanning tree and two non-tree edges, then repeatedly remove leaves and their incident edges. Call this a bicycle core. Since sum(deg-2)=2, its vertices of degree above two consist of one degree-four vertex or two degree-three vertices. Suppress all maximal degree-two paths. The connected multigraph that remains is either two loops on one vertex, three parallel edges between two vertices, or a loop at each of two vertices joined by one edge. Thus for each edge count e there are at most 3(e+1)^3 abstract templates (specify the three ordered path lengths, allowing the two-loop template to use only two lengths). The original graph is simple and bipartite. A bicycle core must have at least six edges: e=v+1 and a simple bipartite graph on at most four vertices has at most four edges.

## 3. Exact weighted bicycle estimate

Put S=sum_{p in Q} 1/p. For any H>=2X, failure of the first-two-hit matching has probability at most

    (H/Y^2) * sum_{e=6}^{|Q|} 3(e+1)^3 2^e S^(e-2).              (1)

In particular, for every fixed c<1/2, if S<=c, the bound is O_c(H S^4/Y^2).

Fix a template of e edges, choose a root and spanning tree by any deterministic rule, orient its edges arbitrarily, and specify the sign of each signed displacement (at most 2^e choices). Choose the root's slot (at most H choices). The tree contains e-2 edges. Assign a prime label to each tree edge; the signed differences now determine every vertex coordinate. Each of the two remaining edges must have a uniquely determined absolute displacement; if it is not an allowed prime or its sign is wrong, the embedding is impossible. Reject repeated vertices and repeated prime labels, or locations outside the slot interval. For each valid embedding all e labels are distinct and the specified first-hit phase of each is forced by the smaller endpoint. If that endpoint does not lie in [0,p), the probability is zero. Otherwise the probability is exactly the product of the e reciprocals. The two forced labels contribute at most Y^(-2). Summing the remaining tree-label weights, even allowing repeats for this upper bound, contributes at most S^(e-2). Count all templates, signs and root positions and use the union bound. The upper bound on the finite series follows by factoring out S^4 and comparing its remaining polynomially weighted geometric series to the convergent series with ratio 2c.

This proof uses two independent cycle constraints without assuming the directions are in generic position. A single cycle is not a matching obstruction.

## 4. Upper expectation, including the smaller primes

An elementary deterministic worst-case bound for primes is O(X^(3/2)/sqrt(log X)). For a band (X/2,X] of m primes, choose k=ceil(sqrt(m))+2 and width H=ceil(X)k. For large X this is shorter than the product of any two distinct band primes (use m<=X). Choose k hits per row. Any pair of rows intersects in at most one site. For a subfamily of t rows, write r_z for its site multiplicities. If its union has fewer than t sites, then Cauchy-Schwarz gives sum r_z^2>t k^2, whereas the pair bound gives sum r_z^2<=tk+t(t-1). This contradicts k^2-k>=m. Hall gives a matching. For bounded X use greedy assignment in m ceil(X) slots. The PNT bound m=O(X/log X) and summation over disjoint dyadic windows prove the asserted uniform O(X^(3/2)/sqrt(log X)) bound.

For a single large dyadic band, apply (1) at H=2ceil(X), Y=X/2, with S=O(1/log X). The failure probability is O(1/(X log^4 X)). Even the trivial greedy fallback O(X^2) therefore gives an expected width O(X). This remains true for all smaller X by increasing the constant.

For the entire set of primes <=T, sequentially match dyadic bands in disjoint consecutive windows of their individually least sufficient widths, handling p=2 separately. The starting slot for each new band depends only on the preceding bands' prime phases. Conditional on all those phases, the unused phases are still independent and uniform, including after translation to that starting slot. Hence the conditional mean cost of each band is O(its upper endpoint), and the sum is O(T). This argument does not assume the random band widths are independent.

Now choose Y=n^(5/6)/(log n)^(1/6). For all primes Y<p<=n, the PNT reciprocal-prime asymptotic gives S=log(6/5)+o(1)<1/4. Formula (1) gives failure probability O(n/Y^2). Use the deterministic O(n^(3/2)/sqrt(log n)) fallback for this top group, and then the O(Y) expected sequential cost for all remaining primes. The first group costs at most

    2n + O((n/Y^2)*n^(3/2)/sqrt(log n)) = 2n+O(Y).

Conditional uniformity still holds for the remaining primes. Thus E W_P(n,a)<=2n+O(Y). Also with probability 1-o(1) the top group succeeds in 2n slots, and the remaining random cost is o(n) in probability by Markov.

If instead one uses the written earlier endpoint upper bound for the deterministic fallback, take Y=n^(7/9)/(log n)^(1/9). Now S=log(9/7)+o(1)<1/3; the same calculation gives the stated upper error O(Y). This latter refinement is conditional on that earlier written analytic theorem, unlike the elementary 5/6 error.

## 5. Lower limit by unavoidable singleton collisions

Fix 0<epsilon<1 and H=floor((2-epsilon)n). Let y=ceil((1-epsilon/4)n) and Q be the primes in [y,n]. The common interval of possible first-hit offsets

    I=[H-y,y-1]

has L=2y-H >= epsilon*n/2 slots and is contained in [0,p-1] for all these primes, for sufficiently large n. A prime p in Q with U_p in I has exactly one hit in [0,H), because U_p+p>=H. Each independent phase selects I with probability L/p>=L/n. By the PNT, |Q| is asymptotic to epsilon*n/(4 log n). The expected number of selected primes is therefore Omega_epsilon(n/log n); its variance is at most its expectation. Chebyshev's inequality gives at least c_epsilon*n/log n selected primes with probability 1-o(1).

Conditional on the selected labels, their U_p are independent uniform elements of I. With t selected labels, the probability they are distinct is zero if t>L, and otherwise at most

    prod_{j=0}^{t-1}(1-j/L) <= exp(-t(t-1)/(2L)).

This tends to zero for t>=c_epsilon*n/log n. Any two equal singleton hits prohibit a matching, so Pr(W_P(n,a)>H)->1. Together with the upper result this proves convergence in probability. The lower expectation follows from E W_P>=H Pr(W_P>H), then epsilon->0; the upper expectation is already established.

## 6. Deterministic rainbow-bicycle capacity for arbitrary phases

This is a separate structural consequence for the worst-case prime problem. Let m distinct odd primes all exceed k-1. Choose an arbitrary k-term integer progression R_p of each direction p, with k>=2, and let A be the union. Form a graph on A by including every pair of points of a row whose indices have opposite parity. Label it by the row. Each row supplies exactly K=floor(k^2/4) distinct edges. Edges from different labels cannot coincide: a common positive gap would be both i*p and j*q with 1<=i,j<k and p,q distinct primes greater than k-1, impossible by coprimality. The graph is simple and bipartite by parity.

Let B_e be the number of distinct edge subsets that are bicycle cores of size e and have all e row labels distinct. If |A|<m, selecting one of the K edges uniformly and independently per row always yields a graph with more edges than vertices, and thus a rainbow bicycle core. For any particular core counted by B_e, the probability it is contained in the selected graph is exactly K^(-e). The union bound proves the exact necessary inequality

    sum_{e>=6} B_e / K^e >= 1.                                  (2)

In particular the total number of distinct rainbow bicycle cores is at least K^6, of order k^12. Conversely if the sum in (2) is <1 for every row subfamily, Hall holds for the original progression family. At k on the n^(1/3-eta) scale, a deficient family thus forces Omega(n^(4-12eta)) actual rainbow bicycle cores. The six-edge cores are precisely K_{2,3} graphs. This is a constraint on actual configurations, not merely relations between their directions. It applies to arbitrary signed phases and independent starts. An upper bound on (2) for unrestricted families is not proved here; no polynomial worst-case improvement follows yet.

## 7. Audit and scope

The deterministic checker check_bicycle.js exhausts all simple graphs on up to six vertices, compares the explicit edge-to-vertex matching algorithm to the excess criterion, and checks the leaf-pruned core and its degree pattern. It also exhausts two small prime phase boxes, verifies an explicit six-prime K_{2,3} configuration and both other abstract core types, exercises independent opposite-parity pair selections, and checks exact singleton collisions. See audit.json for actual counts. The small phase boxes have no failures; a positive arithmetic control uses primes 31,37,43,61,67,73 and offsets 12,6,0,12,6,0, respectively. The k>2 pair-selection cases are sanity tests, not evidence of a deficient large-scale example. The series bound and limiting theorem are mathematical proofs, not inferred from the finite audit.

The result is about shift averages and necessary worst-case structure. It does not prove the near-linear cash root or its unrestricted modular child, and it does not imply a uniform prime bound. The classical comparison is Erdős–Pomerance, "Matching the natural numbers up to n with distinct multiples in another interval" (1980), section 6, https://math.dartmouth.edu/~carlp/PDF/matching.pdf and the open worst-case problem https://www.erdosproblems.com/860. No external novelty review or native Lean verification has occurred.
