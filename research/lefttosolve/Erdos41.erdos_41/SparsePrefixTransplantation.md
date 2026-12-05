# Prefix transplantation with a scale depending only on the number of old points

Use the notation d_n, d_{m+n}(P), c_P and M=max(P) of PrefixTransplantation.md. For any prescribed normalized B₃ prefix P of size m≥1, put
\[
 L=m+1,\qquad h=\binom{m+1}{2},\qquad u=\binom m2,\qquad
 B=2\binom h2+3hm+2u,\qquad K=6m^2+1.
\]
For n≥1 let J=B+Kn. Then
\[
 d_{m+n}(P)\le\max\left(c_P,\max_{1\le i\le n}
       \frac{3M+L+L d_J (B+Ki)^3}{(m+i)^3}\right).                 \tag{1}
\]
Given any infinite B₃ tail with limsup t_j/j³=C, one can realize the prescribed prefix and have limsup a_j/j³≤(m+1)(6m²+1)³ C. This eventual multiplicative loss depends only on m, independently of the sizes or spacing of the entries of P. The earlier direct embedding has the sharper factor 4M+3 when M is modest and embeds the entire tail without thinning.

## Keeping a bounded fraction of every prefix

Start with any increasing B₃ tail T of length at least J, or an infinite one. Among the L=m+1 residue classes at least one s is missing from P. Choose the integer r≡s mod L in (3M,3M+L]. We will append numbers r+Lt from a suitably chosen subsequence of T. Purely old triples cannot collide with any triple containing a tail entry. Two-tail versus three-tail equality is impossible modulo L since it would force an old point p≡s. Equalities with three tail terms on both sides reduce to B₃ in T. The remaining cases are handled below.

An ordinary positive difference in T has at most one ordered pair of endpoints by its Sidon property. An uncancelled signed triple a+b−c with c different from a,b has at most one representation with its positive pair unordered: comparing two, B₃ gives the multiset equality {a,b,c'}={a',b',c}, which forces c=c' and then equality of the positive pairs.

* With one tail entry on both sides, unequal old pair sums would force a nonzero tail difference equal, up to sign, to (v−w)/L for v,w∈2P. For each of at most binom(h,2) positive candidate differences, remove both endpoints of its unique realization in T if present.
* With one tail entry on one side and two on the other, write x+y−z=(v−p−r)/L for v∈2P and p∈P. This is negative because r>3M, so z cannot equal x or y. Each of at most hm integer targets has at most one uncancelled representation. Remove its at most three vertices.
* With two tail entries on each side, unequal old entries would force a positive pair-sum difference d=|p−p'|/L for one of at most u integer targets. When d is an ordinary T difference v−w, any representation a+b−c−e=d has {a,b,w}={c,e,v}, so a positive vertex is v and a negative vertex is w. Remove these two endpoints. For all other positive targets, retain their representations for the graph construction below.

These preliminary removals cost at most B vertices in total. Fractional targets in these formulas have no representations in T.

For d from the last bullet which is not an ordinary difference of T, every representation a+b−c−e=d is uncancelled: an equal entry on opposite sides would produce an ordinary difference. Fixing a positive vertex a leaves a signed triple b−c−e, whose negation is an uncancelled signed triple with unique representation. Thus a vertex belongs to at most one representation on the positive side, and likewise to at most one on the negative side. Joining every distinct pair of vertices in each representation creates a graph of maximum degree at most six per target d. This construction kills all remaining two-tail versus two-tail collisions in an independent set.

With one tail entry on one side and three on the other, the equation becomes x+y+z−w=(v−2r)/L for v∈2P. Its fixed target is negative, so w differs from all three positive vertices. For a fixed positive vertex, removing that vertex leaves an uncancelled signed triple of specified value and hence determines the unordered remaining terms. A fixed negative vertex determines the full positive triple by B₃. Thus there are again at most two incident representations per vertex and at most six graph neighbors per target. Include these edges too, for at most h integer targets.

The union of these graphs has degree at most 6(h+u)=6m². Scan the surviving elements of T in increasing order, selecting each one which has no selected neighbor. In the first B+Ki original vertices, at least Ki survive the preliminary deletions. Each selected vertex accounts for itself and at most K−1 rejected neighbors, every rejection being caused by an earlier selected vertex. Consequently at least i vertices have been selected by this point. The selected sequence t'_i obeys t'_i≤t_{B+Ki}. By all the exclusions above the union of P with the appended r+Lt'_i is B₃. Trivial equal-template cases reduce to the Sidon or B₃ property of P or T by cancellation.

Using a length-J optimizing T now proves (1). In the infinite case the offset disappears after division by (m+i)³, while (B+Ki)/(m+i) tends to K. This proves the limsup assertion.

For an explicit reversed finite implication put U=max(K,(B+K)/(m+1)). If d_{m+n}(P)≥H>c_P, (1) gives
\[
       d_J\ge \frac{H-(3M+L)/(m+1)^3}{L U^3}.
\]
Here (B+Ki)/(m+i) is monotone in i or constant and its supremum on i≥1 is U. This quantitative comparison has no implication that the rooted or unrestricted optima actually diverge.
