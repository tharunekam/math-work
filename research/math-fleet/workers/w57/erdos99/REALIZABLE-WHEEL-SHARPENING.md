# Sharpening the realizable wheel bound to three eighths
Follow-up to 10ae4a12250b1ea1a98c4d3fd2a78606ebb6c636 on this branch. Same hypotheses and notation; written mathematics, not Lean-checked. In particular S is a Tutte–Berge separator of the actual strictly nonunit graph G, I the singleton components, F the near triangle count, W the face slack, d=6m-F. The prior proof showed s-b_S<=W and W+o+4e<=d.

## A stronger local weight bound
Let p be a good vertex in S, and u a good singleton neighbor in I. Let v,w be the two neighbors of u along the rim of p's wheel (the predecessor and successor of u among p's six neighbors). In the cyclic order of u's six neighbors, v,p,w occur consecutively, up to reversing the order: the two empty triangles upv and upw occupy the two sides of up. For v in I, the other triangle on uv has third vertex in S, because every triangle must contain a nonunit edge and u,v are distinct singleton components of G-S. This third vertex is the neighbor of u immediately beyond v away from p in u's full wheel. For v in S, use v itself instead. Apply the same reasoning to w. The chosen vertices on the two sides, when present, are distinct from p and each other, as the six neighbor slots around u are distinct. Consequently, if j(u) counts how many of the two flanking rim neighbors of u are in I or S,

    k(u) >= 1+j(u),
    weight(u,p) <= 1/(1+j(u)).

Bad singleton neighbors have weight zero, so the same numerical upper bounds can be used for them.

The rim has six slots labelled I,S,C, with C denoting nonsingleton component vertices outside S. A nonunit rim edge must have at least one S endpoint or two C endpoints. Hence six I slots are impossible. If there are five I slots, the sole other slot must be S, and every I slot has two I-or-S flanks; total weight at most 5/3.

For four I slots there are two other slots. If these are consecutive, there is a single run of four I slots; its two interior weights are at most 1/3 each and its endpoints at most 1/2 each (total 5/3). If the other slots are not consecutive, at least one is S, as otherwise every rim edge is incident to a singleton and has neither endpoint in S. The I runs then have lengths 2+2 or 3+1. In the first case, each run has one end flanking S with weight <=1/3 and one other end with weight <=1/2, total <=5/3. In the second case, the run of three has middle weight <=1/3, one end <=1/3 and the other <=1/2, and the isolated I weight <=1/2, total <=5/3.

For three I slots, a consecutive pair contributes at most one and the third at most one. If there is no consecutive pair, I and non-I alternate; at least one S is required for a nonunit rim edge, so two I slots flank S and each weighs <=1/2, with the third <=1. For at most two I slots the conclusion is immediate. Thus every good S vertex receives weight at most TWO.

This proof only uses full wheels, actual unit/nonunit edge constraints, and triangle hitting. In the prior rim angle proof, the fact that all gaps are <pi can also be seen directly: every pair of neighbor rays has smaller angular separation at least 2 asin((1-(L-1))/2), which is > pi/5 for L<=1.01 by the radial triangle inequality or the prior cosine bound. The five other gaps then exceed pi, ruling out a gap >=pi.

## Sharper global bound
A bad S vertex receives at most six. Counting total weight t-b_I gives

    t-b_I <= 2(s-b_S)+6b_S,
    n-2m = t+o-s <= s+4b_S+b_I+o
                  <= W+5b_S+b_I+o <= d+5b.

Thus

    8m >= n+F-5b >= 3n-7b.                               (1)

With the prior original-optimizer Voronoi bound b<=27(D+1/sqrt(3))/eps, 0<eps<=1/1200, the matching of original strictly nonunit edges in (1,1+12eps] has size at least

    [3n-189(D+1/sqrt(3))/eps]/8.

As eps->0 and D eps->infinity this gives 3n/8-o(n), improving 4n/11-o(n) from the first commit in this handoff. At D>=1,200,000 and eps=1000/D, b<n/25 by the earlier numerical argument, hence m>17n/50. Squared rational lengths on this matching have reduced denominator at least D^2/(24000D+144000000). Thus removing floor(17n/50) exceptional sites cannot eliminate every matched edge.

The conclusion is an obstruction, not an exact unit triangle, and not a shortening proof. The original narrow-window 8/D result is unchanged. No new native Lean acceptance. The independent local finite arithmetic checker can verify the weight maxima but cannot substitute for the planar argument.
