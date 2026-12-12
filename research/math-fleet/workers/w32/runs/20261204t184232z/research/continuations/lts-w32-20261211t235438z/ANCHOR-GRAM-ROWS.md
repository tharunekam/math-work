# Adaptive anchor Gram-row decoding (research only)

Exact target Erdos661.erdos_661; generation 141. The following is a restricted-model theorem, not the balanced root.

Let B>=1 be an integer and m_i>4B² pairwise coprime positive integers, Q=prod_i m_i, w_i=Q/m_i. Let A,C be arbitrary disjoint n-element masks of the word cube ({0,...,B}²)^g, represented by the integer point sum_i w_i a_i. Reducing coordinates modulo m_i proves injectivity. For an edge let d_i=a_i-c_i, z=sum w_i d_i, D=|z|² and s_i=|d_i|². Since 0<=s_i<=2B²<m_i and gcd(w_i,m_i)=1, D mod m_i uniquely determines s_i from D=w_i² s_i mod m_i.

For equal actual labels, use primes or composites equally: subtract the two norm expansions after cancelling every diagonal term, divide by 2Q (an exact integer equality), and obtain
    sum_{i<j} c_ij Q/(m_i m_j)=0,
where c_ij=d_i·d_j-d'_i·d'_j, c_ij=c_ji. Cauchy gives |c_ij|<=floor(2 sqrt(s_i s_j)). In particular it is zero if either row is inactive. Modulo m_i, all terms not incident to i vanish.

Call a nonzero row i of the decoded norm word relation-free if the only tuple of integers e_j with |e_j|<=floor(2 sqrt(s_i s_j)) and
    sum_{j != i} e_j Q/(m_i m_j)=0 mod m_i
is the zero tuple. This is a finite exact test, depending only on the label's decoded word, not a necessary-condition count asserted to be attained. Any equal-distance label with such an anchor recovers the whole Gram row (d_i·d_j)_j: its difference satisfies precisely the displayed congruence. The test allows the anchor to vary with the label.

Fix a pin a. For any good label (at least one relation-free nonzero row), choose its least good row i. For each fixed anchor displacement d_i, the recovered Gram row determines d_i·z. Together with |z|² this places z at the intersection of a line and a circle, at most two points because d_i !=0. The anchor digit of the opposite endpoint is a grid point on a circle around a_i with prescribed squared norm s_i. At most 2(B+1) such digits exist (fix first coordinate, at most two second coordinates); for B=1 at most two. Therefore each good label has at most 4(B+1) neighbors at any pin, or at most 4 when B=1. If d_good(v) counts actual opposite edges with good labels, then
    K >= max_v d_good(v)/(4(B+1)), and for B=1 K >= max_v d_good(v)/4.
In particular, for fixed B a root-scale construction must have max good degree o(n/sqrt(log n)); even the total number of good edges must be o(n²/sqrt(log n)). This is a genuine necessary condition on actual mixed labels, not an upper-envelope estimate.

## Uniform single-anchor corollary

The full coefficient box |e_j|<=4B² suffices for every nonzero row word. It is relation-free whenever
    m_i > 4B² sum_{j != i} Q/(m_i m_j).
Indeed the absolute integer sum is then strictly smaller than m_i, hence zero; reducing this integer zero sum mod m_j and using coprimality forces e_j=0 because |e_j|<=4B²<m_j. More generally the finite short-relation test can pass well below this dominance threshold. Any single full-box relation-free active row suffices; other moduli may have arbitrary short relations and there is no requirement of global Gram injectivity. There is always a pin with at least n/2 opposing points differing at any active row: if some pin in A has <=n/2 matches in C, use it; otherwise all A row digits must equal the unique strict majority digit of C. Since the row is active in A union C, a C pin with another digit differs from every A point. Therefore
    K >= n/(8(B+1)), and K >= n/8 for B=1.
This excludes arbitrarily sparse masks even with growing g, provided fixed B and one active relation-free row. One may put an arbitrarily large split prime beyond all earlier blocks (which may carry growing weighted prime mass) and still have this obstruction. Large inactive rows can be removed and the argument rerun on the active moduli. There is no claim that arbitrary multiple separated blocks necessarily have a relation-free active row.

## Experiments and exact replay

The deterministic sparse-mask search uses six scopes and 1500 proposed replacements per scope. It minimizes the complete attained palette, with disjointness and fixed n. For each optimized mask compare the original moduli and one full-dominant control (same words, not same raw radii), and a full-box relation-free but non-dominant control. The latter choices are [5,13,53], [29,193,293], [5,13,17,29,1277]. These are pairwise distinct split primes; the replay tests the coefficient boxes exactly. All complete mixed edges are counted, and the independent implementation uses mixed-radix decoding and expanded coordinate dot products. The original script calculates coordinate differences directly, plus a separate local Gram expansion for every edge. All 18 original records are replayed with seven fields checked exactly; six additional controls are counted. The replay independently decodes local residue words and verifies the entire recovered Gram row in every good label fiber. The source and raw JSON are saved beside this note.

An explicit noncongruent Gram coincidence at [5,17,29] (weights 493,145,85) is
    d=((-1,-1),(1,-1),(1,1)), d'=((-1,-1),(1,1),(-1,-1)).
Actual displacement vectors (-263,-553) and (-433,-433) both have squared norm 374978. Their local squared norm words are (2,2,2) but their Gram rows differ. Every digit displacement is realizable between binary endpoints, so this is a true norm equality. The optimized masks at n=8 and n=16 each attain one noncongruent Gram coincidence; the ternary n=64 mask has seventeen. The non-dominant five-row masks do not beat their dominant matched-word controls, which themselves retain non-anchor Gram coincidences. The linear bound is about pinned multiplicity, not a false assertion that all Gram entries are recovered.

Review: the diagonal cancellation precedes division; division uses equality in Z, not a modular inverse of a potentially zero residue. The congruence is on an integer coefficient box and uses nonzero anchor only. A pin uniquely identifies its opposite point from its displacement, so the two-circle/line bound is a bound on actual endpoint fibers. Active-row case includes both possible pin colors. The search is heuristic and not globally optimal; its LCG has low-bit correlations, no distributional inference is made. Same-worker proof review and separate arithmetic replay, not an external independent reviewer. No asymptotic construction, full root proof, official checker acceptance or publication.
