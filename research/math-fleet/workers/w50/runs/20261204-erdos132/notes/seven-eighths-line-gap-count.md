# A seven-eighths-power collinear subset gives half-linearly many rare lengths

For an n-point planar set let h sites lie on a line and let D,R count, respectively, all positive realized distances and those with at most n unordered occurrences. There are absolute C,C′ such that when h≥C n^(7/8),

    D ≥ n−C′ n^(12/5) h^(−8/5),
    R ≥ n/2−C′ n^(12/5) h^(−8/5).

Thus h/n^(7/8)→∞ implies R≥(1/2−o(1))n, including when h=o(n). If A is noncollinear and C is sufficiently large, the fixed-density sharp estimate extends to this entire regime, with an absolute constant C″ for large h:

    R ≥ floor(3h/2)−exp(C″ log h/loglog h).

Normalize the chosen line to be horizontal. Let the M distinct occupied levels have heights y_i and populations a_i. For each nonnegative gap v, define W_v as the maximum of min(a_i,a_j) over level pairs with |y_i−y_j|=v. For each integer t≥1 consider the set I_t of heights of levels with at least t sites. Differences from the minimum element give |I_t| distinct gaps with W_v≥t. Thus the M largest W_v dominate the sorted populations a_i coordinatewise, and their sum is at least n.

For each of these M gaps v>0, choose a pair of levels witnessing W_v. Across their union choose a site with globally smallest horizontal coordinate as pin. Every site on the opposite level lies weakly to its right. The Euclidean distance across v is strictly increasing with the nonnegative horizontal displacement. Hence one pin realizes a palette of at least W_v distinct values, with target level containing at least W_v sites. At v=0 use the leftmost site on a most populous row and lose only its zero distance.

We may assume D≤2n, since otherwise both estimates follow from the edge budget R≥D−n/2. Any individual level's horizontal difference set has size ≤2D+1. For two of the pinned palettes at different gaps, of target sizes u and w, a common length gives x²+v²=y²+v′². Taking the appropriate orientation and x,y≥0, the points lie on x=sqrt(y²+c), c>0. The translated graph incidence estimate with the negatives of the two target sets uses grid widths at most 2D+1. Their intersection thus has size O(n^(4/3)/(uw)^(1/3)+n²/(uw)+1). The same estimate for arbitrary pins on distinct absolute heights uses up to two convex/concave branches. Taking one pin from each of q=ceil(8n/h) positive absolute heights relative to the core line would yield D≥qh/2−O(q²(n^(4/3)h^(−2/3)+n²h^(−2)+1))>2n if h≥C n^(7/8) with C sufficiently large. Thus M=O(n/h). [Translated incidence proof](https://github.com/tharunekam/math-work/blob/d49864bd6f1f2d3624f1d16d4677d17039d98393/research/math-fleet/workers/w50/runs/20261204-erdos132/notes/sharp-rare-distances-from-a-dense-line.md)

Discard from the selected M gaps all those with W_v<s. They have combined weight at most Ms. Inclusion–exclusion for the remaining palettes gives

    D ≥ n−1−Ms−O(M²(n^(4/3)s^(−2/3)+n²s^(−2)+1)).

With s=ceil(n^(4/5)M^(3/5)) the loss is O(n^(4/5)M^(8/5)), since the quadratic-grid term is O(n^(2/5)M^(4/5)) and M≤n. Substituting M=O(n/h) proves the D inequality. Subtracting the bound n(n−1)/(2(n+1)) on the number of frequent lengths proves the R inequality.

For h≥n/4 and A noncollinear use the linked Chang factorization theorem with fixed density 1/4; its constant is absolute. For h≤n/4 choose C so large that the present R estimate gives 2n/5, which already exceeds 3h/2. This proves the final bound and retains the sharp primorial examples. Under any fixed density the same gap-weight argument, using Chang's subpolynomial overlap bound for any two vertical gaps, also gives R≥n/2−exp(Oδ(log h/loglog h)).

The W50 root-level line-gap-count.md introduced the gap weights W_v. The present argument uses only their M largest entries, a single well-chosen pin for each, and the incidences with both unequal-size translation sets to obtain the polynomial-density threshold. Sheffer–Zahl–de Zeeuw previously showed that D=o(n) precludes a line of size Ω(n^(7/8)); the present conclusion bounds actual rare multiplicities. [Sheffer, Zahl and de Zeeuw, *Few distinct distances implies no heavy lines or circles*](https://arxiv.org/abs/1308.5620)
