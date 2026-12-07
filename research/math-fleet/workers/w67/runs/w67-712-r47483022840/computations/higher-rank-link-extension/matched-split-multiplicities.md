# Matched split-colour links: allowing two repeated colours

Independent continuation of multiple-multiplicities.md. This is a mathematical proof of a strengthened *construction*, not an official kernel receipt and not an exact limiting density. The foreground's signed and weighted cases are untouched.

Let e(n,r,k) be the registered clique extremal number and d(k,r) its limiting normalized density. Fix k>r>=4, a,b>=2 with a+b=r, and n>=r. Set q_s=k-s-1 for s=a,b. Suppose n-2 is divisible by both q_a and q_b; let h_s=(n-2)/q_s. Such n exist arbitrarily large. Choose a matching of M=floor(n/2) pairs of base colours, orienting each pair (i,j) to designate multiplicity a at i and b at j. If a=b this orientation has no mathematical effect. Take a clone size t divisible by q_a and q_b.

For a companion rank p=r-s define P_s to be the number of p-edges in the balanced complete q_s-partite p-graph on n-1 colours:
  
    P_s = choose(q_s,p) h_s^p
        + choose(q_s-1,p-1) h_s^(p-1).

Here q_s>=p since k>r. Define B_s=P_s when s is a or b (once if equal), and B_s=e(n-1,r-s,k-s) for other s in [2,r-2].

## Construction and exact count

Use an extremal base family on n colours and an independently extremal internal family of size t in each block. Retain all-distinct edges and monochromatic edges exactly as in multiple-multiplicities.md.

For each colour i and multiplicity s in [2,r-2] choose a link. If this is its designated multiplicity and i is matched to j, label the clones of the n-2 colours other than i,j by q_s types, h_s whole colours per type. Label the t clones of j equally among the q_s types. For an edge with exactly one repeated colour i of multiplicity s, its p=r-s companion vertices must have distinct colours and distinct types in this designated link. For all nondesignated links use an ordinary lower-rank clique-free link on the other n-1 colours, with B_s edges (balanced complete multipartite for s=a,b, extremal otherwise).

There is one extra edge pattern: for each oriented matching pair (i,j), accept a set with a vertices of colour i and b of colour j exactly when the a clones have distinct types in j's designated link and the b clones have distinct types in i's designated link. These tests only refer to the respective split partner block. Reject every remaining mixed pattern, in particular those containing r-1 vertices of a colour.

The designated link contributes exactly P_s*t^p single-repeat companion sets: those avoiding j give choose(q_s,p)*(h_s*t)^p; those using one j clone give t*choose(q_s-1,p-1)*(h_s*t)^(p-1). Thus splitting the partner preserves the cross-colour contribution of a balanced q_s-partite link on n-1 colours.

For each matching pair the two-repeat contribution is exactly

    choose(q_b,a)*(t/q_b)^a * choose(q_a,b)*(t/q_a)^b.

The edge types are disjoint. For the two-repeat type the matching pair and its orientation are fixed, so even if a=b there is no double counting. Hence the constructed family has exactly

    t^r e(n,r,k) + n e(t,r,k)
    + n sum_{s=2}^{r-2} choose(t,s) t^(r-s) B_s
    + M choose(q_b,a) choose(q_a,b) (t/q_b)^a (t/q_a)^b

edges.

## Clique exclusion (including multiple repeats)

Suppose a k-clique exists. A monochromatic clique contradicts its internal family; a clique with distinct colours contradicts the base family. In a mixed clique a colour occurring at least r-1 times gives a forbidden (r-1,1) edge. Otherwise some repeated colour i occurs exactly s in [2,r-2]. Fix ALL s of its vertices, and consider the other k-s vertices.

If (i,s) is not designated, every (r-s)-subset of those remaining vertices must have distinct colours and belong to the ordinary link: the added two-repeat pattern cannot contain the fixed full fibre with this multiplicity. Every pair of remaining vertices extends to an (r-s)-subset since 2<=r-s<k-s. The entire remainder projects injectively and its image is a forbidden (k-s)-clique.

If (i,s) is designated, every (r-s)-subset of the remainder must have distinct TYPES in the designated link, whether the corresponding edge is a single-repeat edge or an admitted two-repeat edge. For the latter case the matching condition forces the partner and the required multiplicity; the link condition on its clones is precisely the distinct-types test. Again every pair extends to an (r-s)-subset. The k-s remaining vertices therefore have pairwise distinct types, impossible with q_s=k-s-1 types. This argument does not require the remaining vertices to have distinct base colours. In both cases the whole fixed fibre, not an arbitrary subset of it, is necessary.

## Limiting inequality

Divide the count by t^r and let t tend to infinity through multiples of lcm(q_a,q_b). The preexisting normalized-density convergence, together with choose(t,s)/t^s -> 1/s! and choose(nt,r)/t^r -> n^r/r!, gives

    (n^r-n)d(k,r) >= r! e(n,r,k)
      + n sum_{s=2}^{r-2} (r!/s!) B_s
      + M r! choose(q_b,a) choose(q_a,b)/(q_b^a q_a^b).

This is a strict improvement over the earlier construction with the same specified B_s. When a companion rank is >=3 its balanced multipartite link need not be extremal; do NOT claim an improvement over an independently optimal link without comparing the numbers. The result works at all ranks >=4 but does not give the root.

## Rank four: strict improvement even over optimal links

For r=4, a=b=2 and q=k-3. All B_2=P_2 are exact graph Turan numbers T_q(n-1), so the new term strictly improves the previous simultaneous-multiplicity/internal-block bound whenever n-2 is divisible by q and M>0:

    (n^4-n)d(k,4) >= 24 e(n,4,k) + 12 n T_q(n-1)
                        + 6 M (q-1)^2/q^2.

For k=5, n even, q=2, this reads

    (n^4-n)d(5,4) >= 24 e(n,4,5) + 12 n floor((n-1)^2/4) + 3n/4.

For example e(6,4,5)=12: each missing 4-set hits two of the six 5-sets, so at least three are needed, and the complements of the three pairs of a perfect matching suffice. At n=6 this gives d(5,4)>=483/860, compared with 24/43 from the previous bound at the same base order. This is not a claim that either number is globally sharp or the best known lower bound.

## Status and next steps

The proof is independent of all signed finite computations. The current 89-module core manifest (blob 9ec31957afa58de3886d52ee60b375dfcf1041c3) has 599 audits. The seven queried native runs are queued with no artifacts. The exact requested bootstrap URL returned curl exit 6 (DNS); no new Lean compiler verdict exists. Formalize the designated link type projection using the existing full-fibre proof, then its disjoint count and limit transport. Preserve the distinction between this new constructive bound and an exact non-circular density.
