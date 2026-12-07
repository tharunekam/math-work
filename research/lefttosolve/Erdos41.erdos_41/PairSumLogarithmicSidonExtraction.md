# A single infinite subset of the pair sums with logarithmic difference multiplicity

Let A={a₁<a₂<⋯} be any infinite ordinary integer B₃ sequence. There is one infinite S⊂A+A and absolute constants c,C>0 with the following properties. Write r_S(t)=#{(s,s')∈S²:s−s'=t} and D=A−A.

* r_S(t)≤1 for every nonzero t∈D.
* r_S(t)≤C log(2+|t|) for every nonzero integer t, counting the entire infinite S.
* In every sufficiently large dyadic rank block [M,2M), at least c M^(3/2) members of S are sums of two distinct sites of that block. The selected sums within this block have mutual spacing at least c M^(3/2). On an individual block their maximum proper difference multiplicity is at most C log M/log log M.
* If a_i≤D₀ i³, then |S∩[0,X]|≥c_(D₀)√X for all sufficiently large X. For every sufficiently large H there are at least c_(D₀) H integers 1≤t≤H with r_S(t)≥c_(D₀) log H. All these t are absent from A−A. Thus uniform o(log t) in the full difference bound is impossible under the cubic cap. Each such t has a matching of Ω_(D₀)(log H) four-distinct-site records in A.

The choice works simultaneously at all levels. A single finite high-density block is insufficient for the last conclusion.

## A sparse choice of pairs with exact native-gap suppression

At ranks M=2^j use only the sites with ranks in [5M/4,7M/4), ignoring finitely many small j. Write N=M/2 for this block size. Choose a power of two q maximal subject to 2q²≤N. On N slots use the affine incidence graph with points (x,y) and lines (u,v) over F_q, adjacent when y=ux+v. Add isolated vertices to fill N. This graph has q³≥c₀M^(3/2) edges, maximum degree q≤√N and no four-cycle. Uniformly permute its N slots onto the eligible sites, independently over blocks. Each chosen edge {a,b} supplies the integer label a+b, unique over all choices by B₂.

If an oriented difference of two pair labels is t=a−b≠0 for a,b∈A, triple uniqueness requires the two chosen edges to be {a,x},{b,x}. The ordered pair (a,b) is determined by t, and both edges must occur in its unique common rank block. A pair of distinct graph vertices has at most one common neighbor. This proves the first assertion for every realization and after arbitrary deletions.

For t outside A−A all records (a+b)−(u+v)=t have four different sites. A fixed positive site a determines at most one record: u+v−b=a−t and b∉{u,v}; equating two such signed triples pins the negative site and the unordered positive pair by B₃. The same is true for a fixed negative site. Thus the four-site records at a given t can be partitioned into five families of mutually vertex-disjoint records: the graph of intersecting records has maximum degree at most four. The coloring can be performed on each finite truncation, independent of the random labeling.

The size exponent is optimal under native multiplicity one, even if all nonnative differences are ignored. On n sites, draw the edges for the selected proper pair sums. Two vertices with k common neighbors supply k different occurrences of their native displacement. Thus if native multiplicity is at most g, then ∑_v binom(deg(v),2)≤g binom(n,2). With e edges Cauchy gives 2e²/n−e≤g n(n−1)/2, hence e=O(√g n^(3/2)+n). Including repeated-site pair sums adds at most n labels.

## Matching tails at all ranks

In the uniformly labeled N-slot graph, any prescribed matching of h edges occurs with probability at most (2e q/N)^h. Expose each first endpoint and then its mate without replacement. The conditional chance of an edge is at most q/(N−2i−1) at step i=0,…,h−1. The geometric mean of these decreasing positive denominators is at least that for the full sequence of N/2 terms, which is at least ((N/2)!)^(2/N)≥N/(2e). This bound remains valid at maximal matching size.

Assign each unordered pair e in block M the weight w(e)=M^(−1/2). For any family of vertex-disjoint four-site records the probability of realizing them all is at most the product of K w(e) over their required edges, for an absolute K. This follows by the matching estimate within each touched block and independence across blocks. For fixed t absent from D and all eligible pairs of ranks through B,

    ∑_records w(e)w(f) ≤ ½ ∑_records [w(e)²+w(f)²] ≤ C log(2+B).     (1)

Each site is used at most twice for the fixed t, and each represented block contributes O(M)/M. For records confined to one block the last bound is O(1).

For a disjoint family of records let Z be the number realized and let Λ=K²∑w(e)w(f). By summing over k-element selections, P(Z≥k)≤Λ^k/k!≤(eΛ/k)^k. If the total for t is at least 5k, one of the five colors reaches k. At most O(B⁴) nonzero target integers occur in the initial B ranks regardless of physical diameter. For dyadic B, a sufficiently large absolute multiple of log B makes the global bad-event probability O(B^(−3)); the analogous k=C log M/log log M works on a single block using its O(1) bound. Summing over all large dyadic indices gives simultaneous estimates. By starting at a sufficiently large absolute rank, the total failure probability is below one, so absolute constants suffice with no dependence on a finite exceptional range of the chosen sample.

## Enforcing genuine full-union multiplicities

Before the simultaneous tail argument, impose the following conditioning separately in each block. The expected number of pairs of chosen sums with positive difference at most h is O(h), uniformly in M: native differences cost at most one each; every other shift has O(M) four-site records, of individual probability O(1/M). Put h=⌊ηM^(3/2)⌋, with η a suitably small positive absolute constant. With probability at least 1/2 the number of offending pairs is at most q³/2. Condition each block on this event, then delete at most one chosen label for each offending unordered pair. At least q³/2 labels survive, with all mutual distances greater than h.

Independence between blocks is preserved by the separate conditioning. It increases the product bound for a prescribed matching by at most a factor 2 for each touched block, hence by at most 2 per prescribed edge. Absorb this into K in (1); the subsequent removal only decreases all multiplicities. The preceding probability estimates therefore hold with the spacing and size requirements imposed.

If labels come from different blocks, the later block M is separated from all earlier eligible sites by at least cM consecutive ranks. An interval containing k such sites has length ≥(binom(k+2,3)−1)/3, since all its unordered triple sums are distinct. The difference between any later pair sum and any earlier one is therefore at least c'M³. Within block M it is at least c'M^(3/2). Consequently every occurrence of a fixed t≠0 uses ranks ≤C(1+|t|)^(2/3). Applying the prefix logarithmic bound at that rank proves the bound on r_S(t) over the infinite union.

## Why logarithmic multiplicity is forced in a cubic counterexample

Under the cubic rank bound the retained block has k_M≥c M^(3/2) labels in an integer interval of length at most C_(D₀)M³. Dyadic comparison gives the asserted lower square-root count. For K_(D₀) H^(1/3)≤M≤ε_(D₀) H^(2/3), divide the block interval into bins of H consecutive positions. The number of unordered pairs of distinct labels in common bins is at least (k_M²/(1+C_(D₀) M³/H)−k_M)/2, hence ≥c'_(D₀) H with suitable constants. Here k_M≤CM^(3/2) bounds the subtracted diagonal. Their positive differences lie in [1,H]. Summing over Ω(log H) disjoint blocks gives ∑_(t=1)^H r_S(t)≥c''_(D₀)H log H. The full upper bound ≤C log(2+H) for each t forces a positive fraction above a fixed positive multiple of log H. Native t cannot occur at these multiplicities. The four-site overlap graph has maximum degree four, so one fifth of the records at each such t are site-disjoint.

This is a structural consequence on the actual unrestricted B₃ input and a reduction under a hypothetical positive counting liminf. The construction alone leaves open whether a true B₃ row can supply all its required nonnative records at every scale.
