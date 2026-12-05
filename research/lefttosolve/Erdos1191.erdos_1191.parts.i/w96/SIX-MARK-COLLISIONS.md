# Localized three-sum collisions on six distinct marks

Suppose an infinite Sidon set A has positive critical lower limit L. Fix 0≤α<1/2, β=2−2α and 0≤γ<β. For all sufficiently large integer t and every integer q in [1,t^α], put N=floor((t−1)/q). There are at least cN² ordered triples of directed edges (a,b), (c,d), (e,f) of A, written with smaller endpoint first, with the following properties. The positive constant c depends only on the fixed parameters and a positive lower bound for L.

- All six marks are distinct, exceed t^γ and are at most t floor(t^(β−1)).
- Each of b−a, d−c and f−e is a positive multiple of q below t.
- The edges give the integer identity b+d+e=a+c+f.

Orderings here count representations. An unordered equality between two three-element sets has at most 2·(3!)² possible orderings into the six positions. Thus the conclusion also gives quadratically many distinct three-sum identities up to an absolute constant.

## Counting relations among difference labels

Form S⊆[1,N] from all available labels (v−u)/q in the prescribed endpoint range. Each label determines its edge uniquely by the Sidon property. The disjoint Schur-triple packing proved in [the preceding note](SCHUR-TRIPLE-PACKING.md) gives a fixed κ>0 and, uniformly in q, at least κN triples (u,v,u+v) with all labels disjoint, once t is large.

Apply the arithmetic triangle removal lemma in the cyclic group of order 3N+1 to the three copies S,S,−S. Integer sums of two labels do not wrap to a third label. Removing fewer than κN elements across the three copies cannot destroy the disjoint triples. Consequently the removal lemma yields at least c₀N² ordered solutions u+v=w in S. For example, use ε=κ/16 in the formulation allowing ε times the group order deletions in each of the three sets; 3ε(3N+1)<κN for N≥1.

[Arithmetic triangle removal lemma, Theorem 1.16](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/removal-lemmas-and-approximate-homomorphisms/A0618B680623DD624744FA294C9F2504) · [Combinatorial proof by Král’, Serra and Vena](https://arxiv.org/abs/0804.4847)

## Discarding solutions with shared marks

Use one graph edge for each member of S. Around any vertex, its neighbors belong to a single residue class modulo q and lie within t of that vertex. After shifting and dividing by q they lie in an integer interval of diameter at most 2N. Their positive differences are all distinct, so a degree h satisfies h(h−1)/2≤2N. The maximum degree is O(sqrt(N)). There are at most N edges, hence O(N^(3/2)) ordered pairs of distinct incident edges by summing degrees times degree minus one.

There are at most N triples with u=v, and u=w or v=w is impossible. For distinct labels and any two assigned positions in u+v=w, their labels fix the third label. Thus at most O(N^(3/2)) of the ordered triples have edges sharing a vertex. Since N grows uniformly even at q=floor(t^α), deleting these triples leaves the asserted cN². Rearranging the three surviving gaps gives the six-mark identity.

This is an ordinary proof using the arithmetic removal lemma. Establishing the original conjecture along this route would require ruling out this many localized three-sum collisions for all sufficiently dense infinite Sidon candidates along some sequence of scales. Sidon uniqueness itself constrains two-sums. It provides the incidence estimate above and permits nontrivial equal three-sums.

## Why the endpoint constraint matters

Any perfect difference set of positive integers realizes all N labels at every t and q. Without a bound on their endpoints this yields (1/2+o(1))N² ordered triples with six distinct marks by the same incident-edge estimate, since the full interval [1,N] has N(N−1)/2 ordered Schur triples. Perfect difference sets can have critical lower limit zero. Conversely, suppose one Sidon set realizes at least c_λ t distinct gaps with endpoints below t^λ, for all large t and for exponents λ>1 arbitrarily close to one, with positive constants depending on λ. Then binom(A(t^λ),2)≥c_λ t. Taking t=floor(x^(1/λ)) gives A(x)≫_λ x^(1/(2λ)) for all large x. Such an all-scale example would already supply one Sidon set with A(x)≫_ε x^(1/2−ε) for every ε>0, the separate question in [Erdős problem 39](https://www.erdosproblems.com/39).
