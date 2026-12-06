# Sparse and deletion-resilient defining sets for the cubic moment curve

Write G={(a,a²,a³):a∈F_q} in characteristic greater than three. Call F⊆G a defining set if G is its unique maximal B₃ completion in F_q³. Equivalently no point outside G can be adjoined to F. The equivalence follows because every subset of G is B₃ and any finite B₃ set extends to a maximal one.

* The minimum size of a defining set lies between c q^{3/5} and C q^{3/5}(log q)^{1/5}.
* There are defining sets of size O(q^{3/4}) for which **every** deletion of at most a fixed positive fraction of their sites still leaves a defining set. For each fixed positive fraction any set with this property has size Ω(q^{3/4}). Thus the exponent and order of magnitude in the robust problem are exact.

The constants are independent of q. The sparse upper bounds use random sampling from one explicit algebraic curve. There is also a deterministic construction in terms of multiplicative cosets: if S₁,S₂ are any cosets of subgroups of indices o(q^{1/8}) and α≠β, then γ((α+S₁)∪(β+S₂)) defines G. Indeed the affine automorphism extending γ(t)↦γ(t−α) takes the exceptional vertical line from the [coset-completion theorem](MomentCosetCompletionLoci.md) to the vertical line through γ(α) upon taking its inverse. The corresponding lines through γ(α) and γ(β) are disjoint. Every common completion therefore lies in G.

## A universal lower count

Let n=|F| and suppose every deletion of at most t sites leaves F defining. For each outsider w, form the set of all collision records when w is adjoined. After removing occurrences of w common to the equal triples, any remaining record has the form jw=an integer combination of at most five old sites with coefficients +1 or −1, with 1≤j≤3. There are only boundedly many choices of roles and repetition patterns. Each ordered choice of those old sites determines at most one w, since p>3. Thus the number of all records across all outsiders is O((n+1)^5). Each record uses at least one old site, since the two original three-multisets are distinct. If an outsider had at most t records one could remove one site per record and adjoin it after that deletion. Hence

    (q³−q)(t+1) ≤ C(n+1)^5.

This gives the ordinary Ω(q^{3/5}) lower bound and the Ω(q^{3/4}) lower bound when t is a fixed fraction of n. The argument allows repeated summands, both one- and two-sided occurrences of w, and forbidden witnesses with only one distinct old site.

## Simultaneous sampling bound

For each w∉G the [five-site witness hypergraph](MomentCurveUniqueCompletion.md) on the q curve parameters has E=(1/12+o(1))q² edges, maximum degree at most q, and pair codegree at most four. Its edges are sets of five distinct parameters supporting w+γ(b)+γ(c)=γ(a)+γ(e)+γ(f). For a given w the same five-element set has only one possible unordered partition into three positives and two negatives. Two partitions would have the same positive triple sum because 2 is invertible, violating the B₃ property of the curve. All asymptotics are uniform in w.

Sample each of the q sites independently with probability p₀. Write s=qp₀ for the expected size. For each fixed set R of k sites which might be deleted, only consider hyperedges avoiding R. If k=o(q), at least q²/14 edges remain for every sufficiently large q, since each deleted site meets at most q edges. Let μ be the expected number of remaining sampled edges and Δ the sum of intersection probabilities over ordered pairs of distinct overlapping edges. Then

    q² p₀⁵/14 ≤ μ ≤ q² p₀⁵,
    Δ ≤ 5q³ p₀⁹ + 30q² p₀⁶.

Indeed a first edge has at most 5q other edges sharing one of its vertices. For overlap of size at least two, choose one of the ten contained pairs and use codegree at most four (three choices besides the edge itself); the union of the two distinct five-sets has at least six sites. The first [Janson inequality](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=122) gives the zero probability at most exp(−μ+Δ/2). A second standard form gives exp(−μ²/(2(μ+Δ))): one can thin the list of edge events independently with acceptance μ/(μ+Δ) and apply the first inequality. Sampled ownership of sites in R is independent of edges avoiding R, so when summing over possible actual deletions the probability has an extra factor p₀^k.

For the ordinary upper bound take R empty and p₀=3(log q/q²)^{1/5}. Here μ≥(243/14)log q, while Δ=o(1). The union bound over the fewer than q³ outsiders tends to zero. Also the sample has at most 2s sites with probability tending to one. It therefore has a realization of the required size blocking every outsider.

For the resilient bound take p₀=q^{-1/4} and s=q^{3/4}. Fix R of size k≤10⁻⁶s. The displayed inequalities give μ≥s/14, μ≤s and Δ≤6s when q is sufficiently large. For each w, the chance that all R were sampled and deleting them removes every witness is at most p₀^k exp(−s/4000). The sum of the combinatorial factors for all such k satisfies

    Σ_{k≤10⁻⁶s} binom(q,k)p₀^k ≤ (1+s) exp(10⁻⁶s log(e·10⁶)).

This follows from binom(q,k)p₀^k≤(es/k)^k and monotonicity in k≤s. Its exponential rate is less than 1/4000. Even after multiplying by q³ the total bad probability tends to zero. A realization with at most 2s sites consequently tolerates every deletion of up to, for example, its size divided by 5,000,000 (rounding down). Greedy extraction of disjoint witness edges further shows that for every outsider this same seed contains Ω(|F|) vertex-disjoint five-site witnesses: if a maximum matching has size h, its union of 5h sites hits every edge.
