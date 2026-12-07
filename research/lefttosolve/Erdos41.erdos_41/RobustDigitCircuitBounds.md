# Finite recognition, treewidth, and membership errors

For any set of integers A and d>0, let r_A(d) count ordered pairs of elements with upper endpoint minus lower endpoint d. Identify the 2^J binary strings of length J with [0,2^J), including their leading zeros. All results below concern this entire cube.

## A direct wire bound for arbitrary decomposable circuits

A DNNF is a Boolean circuit with literals and constants at its leaves, OR gates, and AND gates at which the children's syntactic variable sets are disjoint. Child scopes at an OR can differ; no restriction is imposed on variable order, sharing, or overlap of the truth sets of OR inputs. Write w for the total number of incoming OR wires. Suppose the represented set A has r_A(d)≤g at every positive difference, with g≥1. Then

    |A| ≤ max(1, min(2g(w+1), g(w+1) + Σ_{i=0}^{J−1} r_A(2^i))).

In particular every finite ordinary B₃ set with m sites requires at least m/2−1 OR wires. The stronger bound m−J−1 holds as well. Multiplying all sites by any odd integer >1 makes all binary single-bit differences absent, giving w≥m−1 even for a nonsmooth circuit.

A local assignment at a gate assigns only its own syntactic variables. An accepting trace chooses one satisfied child at each OR and all children at an AND. At any occurrence of a gate V, keep the exterior coordinates of an accepting full assignment fixed. Every satisfying local assignment at V can replace the old local assignment: the AND siblings on the path to the root have disjoint scopes from V, and the selected OR branches still suffice. Consequently, if V has two distinct local satisfying assignments, choose two once and for all. Their unsigned binary difference is nonzero and independent of the exterior. Distinct exteriors on which the gate occurs give distinct endpoint pairs for that same difference. There are at most g such exteriors, including across different accepting traces or uses of the same gate.

Treat the root as having full ambient scope by adding a formal unary disjunction wrapper whose child is the actual root and whose missing bits are free. This costs one counted wire. If at most one full assignment is accepted the stated bound holds directly. Otherwise, in a trace for a given word choose a deepest gate V with at least two local solutions. Its chosen children have exactly one local solution each. Decomposability rules out an AND at this position: the union of the children’s scopes is its scope and the product of singleton solution sets is a singleton. A literal or a constant cannot occur either. Thus V is an OR, and the selected child on the associated wire determines a unique local solution. The coordinates in the parent but absent from the child are free.

For each such wire there are at most g exterior choices. If it has no free bit, this already bounds its count. If it has d≥1 free bits, select one. Across all E viable exteriors, flipping that particular bit gives E 2^{d−1} distinct pairs with the prescribed power-of-two difference, so E 2^d≤2g. This proves the first bound by summing over wires. For the second, charge at most one completion per exterior to the wire (all free bits zero). Every other completion is the upper endpoint of an accepted pair differing in just one bit, by switching off any free bit currently set to one. There are at most Σ_i r_A(2^i) such endpoints across the entire circuit. This proves the second bound. False gates on other branches, ambiguity in the trace and unused input variables do not affect the argument.

For false positives F added to any subset T of a Sidon set, r_{T∪F}(d)≤1+2|F|, since each new site can be the upper endpoint of at most one pair of a given gap and the lower endpoint of at most one. There is a stronger stability result for ordinary B₃ sets.

## Protecting sums inside an inaccurate superset

Let T be any finite ordinary B₃ set of m distinct integers. Let F be any t false positives disjoint from T and S=T∪F. There is B⊆T such that for a,b∈B and c,d∈S, equality a+b=c+d forces equality of the unordered pairs. In particular one can take

    |B| ≥ m−t−binom(t+1,2).

A more useful lower bound when t is larger is the following. Set

    u = max(0, m−t−4t(1+t^(1/3))),
    M = t+binom(t+1,2).

Then |B|≥u²/(u+2M) if u>0. In particular |B|≫_C m whenever t≤C√m and m is sufficiently large. The definitions permit arbitrarily many true sites outside S: take T to be just the true sites actually accepted.

Draw a loop or an undirected edge for each pair a,b∈T whose sum also has a different pair representation in S. Its other representation uses at least one false positive by Sidonicity. For f∈F, all equalities a+b=c+f with a,b,c∈T give the same unordered pair a,b. Indeed a+b+c'=a'+b'+c is an ordinary triple equality; c is neither a nor b, since f is outside T, so cancellation in the two unordered triples forces c=c' and the pair agrees. For two false positives there are at most binom(t+1,2) possible unordered pairs, each corrupting at most one true pair. This gives the bound M on all bad true pairs. Erasing one endpoint per bad pair gives the first bound.

Loops made by one false positive and one true site cost at most t sites. For the remaining loops choose one representation 2a=f+f' per distinct midpoint a. Because a∉F these are genuinely distinct false endpoints. Make them the edges of a simple graph on F, with distinct labels a∈T. In an even cycle of length 4 or 6, summing alternating edges would give identical sums of two or three distinct labels on opposite sides, contrary to ordinary B₃. A bipartite subgraph keeps at least half of the edges. If the original graph has e>0 edges, successively delete vertices of degree <e/(4t); this preserves a nonempty subgraph with minimum degree at least e/(4t). In a bipartite graph free of 4- and 6-cycles, all nonbacktracking paths of length three from a fixed vertex have distinct endpoints. For minimum degree d≥1 this implies d(d−1)²≤t and d≤1+t^(1/3). Thus e≤4t(1+t^(1/3)). After removing all troublesome loops at least u vertices remain. The graph there has at most M edges. Ordering the vertices randomly and retaining those first in their closed neighborhood gives an independent set of expected size Σ 1/(1+degree)≥u²/(u+2M), with the real lower parameter u justified by monotonicity. An independent set avoiding the loops satisfies the asserted protection within S.

## Consequence for witness-based local membership tests

A Minkowski circuit uses singleton inputs, ordinary set union, and Minkowski addition. Jukna's Sidon-inside theorem gives at least |B|/2 gates for any binary such circuit producing S when B is protected inside S as above (for |B|≥2); arbitrary singleton inputs are allowed. For S itself Sidon, the sharper classical bound of Gashkov is |S|−1 binary union gates. We use these established results for the robustness consequence.

A binary DNNF with s gates and wires on J bits can be converted into a Minkowski circuit of O((J+1)(s+1)) binary gates for its represented integer support. Encode a partial assignment by its weighted sum on its own variables. A positive literal contributes its bit weight and a negative literal contributes zero. AND is Minkowski addition by disjointness. At each OR extend a child by any absent bits, using a factor {0,2^i} per missing bit, then take union. Do the same at the root. False subcircuits can be removed, or assigned the empty set and simplified. Consequently s=Ω(|B|/(J+1)) for an inaccurate recognizer and the direct bound above is stronger in the exact case.

This also applies when membership has auxiliary Boolean witnesses in a conjunctive normal form of primal treewidth t_w. Precisely, take a nice tree decomposition with L nodes, bags of at most t_w+1 variables, and a place to check each clause in a bag containing it. Include any needed single-child check nodes in L. A table at each node, indexed by the bag assignment, represents the satisfying assignments below the bag on forgotten variables. At a forget node take OR over the two values, conjoining the corresponding literal if the variable is a visible output bit. At an introduce node restrict to the smaller bag. At a join take AND: the forgotten variables are disjoint by the tree-decomposition property. Clause checks are constants once the bag is fixed. An empty root completes the construction. Auxiliary variables are existentially forgotten with no literal, and this preserves decomposability. This yields O(L 2^{t_w+1}) DNNF gates and wires. Standard nice decompositions and clause-check locations have polynomial size for polynomial-size formulas, including isolated visible bits as needed.

Suppose m≥c 2^{J/3} true sites are captured on every sufficiently large J-bit cube, and the membership CNF has size polynomial in J. For exact acceptance the direct circuit bound gives

    t_w ≥ J/3 − O(log J).

The same lower bound holds with an arbitrary t≤C√m false positives, by the protected subset theorem and the Minkowski conversion. More generally all the estimates apply at each individual horizon where the true-site bound holds. No assumptions about the computability of an infinite row are built into Erdős 41. Finite cubic-size B₃ rows also satisfy these lower bounds at their own horizons; the estimates alone do not establish vanishing of the infinite lower density.

## References

- A. Darwiche, “Compiling knowledge into decomposable negation normal form,” IJCAI 1999. https://ijcai.org/proceedings/1999/42
- S. Jukna, “Sets with large Sidon sets inside them are hard to produce,” Theorem A, with references to Gashkov's exact Sidon gate bound. https://web.vu.lt/mif/s.jukna/tropical/sidon-inside.html
