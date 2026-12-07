# A quantitative independence interval for every full positive higher Vega graph

Let d≥3 and let Γ be the full physical Vega graph of index d, with k=3d+7 sites. Give every site a positive real weight, altogether of mass one. Write μ for the smallest site weight, α for the greatest weight of an independent set, and β for the least unordered edge mass of a half. The following explicit power of μ gives a positive upper-independence interval and a strictly positive saving on the entire interval.

Put n=k−2, E=n·4ⁿ, and
\[
 m_k={k\choose\lfloor k/2\rfloor}
       +k{k-1\choose\lfloor(k-1)/2\rfloor}+k+(9d+3),
 \quad C_k=\max\{400{k\choose2}+4,\,11,\,2n+2m_k\}.
\]
Define
\[
       G_k(\mu)=\left(\frac{\mu}{2^{5+\lceil n/2\rceil} C_k}\right)^E .
\]
For every such weighting,
\[
  0\le 2/5-\alpha\le G_k(\mu)/100
  \quad\Longrightarrow\quad
  \beta\le 1/50-G_k(\mu)/200 .
\]
For α>2/5 the usual large-independent-set bound is strict. Thus all full positive weightings with α≥2/5−Gₖ(μ)/100 have a strictly sparse half. At each fixed index the width and the saving depend polynomially on the smallest site weight. The exponent and prefactor are large. The estimate covers every maximizing independent set, including the six exceptional owner types in the separate neighbourhood-packing argument. [Full-positive critical theorem](https://github.com/tharunekam/math-work/commit/5eda81bc6d8b3364ad17950feee0b6be0145ddef) · [All-index count of maximal owners](https://github.com/tharunekam/math-work/commit/b411f973c6c219affa4dda040a32bdc26ddb5e88) · [The stronger quadratic saving under neighbourhood packing](https://github.com/tharunekam/math-work/commit/2f750386b76845edc662e2e55f1e32bfc7849a14)

## The critical slice bounded away from the coordinate faces

Fix a positive integer M and a weight z of independence ratio 2/5 whose smallest site has mass at least 1/(2M). Fix a maximizing set I. The two groups I and its complement have masses 2/5 and 3/5. Scale the weights by five and eliminate one coordinate in each group using their respective totals two and three. There are n=k−2 remaining variables.

Use closed chambers of the normalized physical simplex on which every half-filling order takes a fixed subset and finishes at a fixed pivot. Taking chamber closures covers repeated half-sum ties. The inclusion-maximal subsets of weight below one half at a generic chamber point form an antichain. These at most the largest binomial coefficient in row k inequalities determine all closed half-sum signs by complementarity and nonnegativity. There are at most k times the largest binomial coefficient in row k−1 distinct pivot-prefix templates in any one chamber. For a uniformly random ordering, a particular prefix of size j followed by the specified pivot has probability 1 divided by k times the binomial coefficient of k−1 choose j. Exactly one template occurs for each order. These are the counts used in mₖ. [Full derivation and finite-template replay](Full-physical-critical-strip-and-collars.md)

For each template, in the scaled coordinates v, let Y equal 2vᵢ on the fully selected sites, 5−2v(B) on the pivot, and zero elsewhere. Its unordered physical energy is Q/100, where Q is the sum of YᵢYⱼ over graph edges. An energy minimizer can be chosen from the templates: moving two unfinished coordinates oppositely gives a linear or concave quadratic, with an endpoint of no greater cost. Choose a cheapest Q₀ using closed quadratic comparisons. On this piece g=2−Q₀ is an integral quadratic polynomial and the physical saving below 1/50 is g/100.

There are at most 9d+3 independent-owner constraints, by the physical all-index owner enumeration. The k inequalities 2Mvᵢ≥5 enforce positivity and the stated lower mass bound. Together with the walls and template comparisons this gives at most mₖ inequalities. Every piece is compact. Every one of its points has full positive support, so the all-index critical theorem makes g strictly positive there, including on the boundary of the piece.

Every affine endpoint coordinate has constant term bounded by ten and variable coefficients bounded by two in absolute value. Each coefficient of a product of two such entries is at most 100 in absolute value. Consequently the integer quadratic matrices, linear coefficients and constants for the cost comparisons and objective are bounded by 400 times the binomial coefficient of k choose two, plus four. Each of the k lower-capacity inequalities has height at most 6M+5 after the two eliminations. All other linear inequalities have smaller height. In particular both the integer height H and 2n+2mₖ are bounded by CₖM.

By the compact quadratic-program bound of Jeronimo, Perrucci and Tsigaridas, the positive minimum is at least (2^(4+n/2) max(H,2n+2mₖ))^(−n·4ⁿ). This applies separately to each nonempty closed piece. The estimate holds on their finite union and for every possible owner. [Published Theorem 1.1 and its quadratic specialization](https://doi.org/10.1137/110857751)

## Transport below the critical ratio

Given the original positive w, choose M=ceil(1/μ). Then M≤2/μ. If t=2/5−α belongs to the displayed interval, then 0≤t<1/100. Rescale a maximizing independent set I to total mass 2/5 and its complement to 3/5. Call the result z. It has total variation distance t from w. For each independent J, the weight of I−J was at least that of J−I; the former scales upward and the latter downward. Thus I still maximizes at z. The outside scaling factor (3/5)/(3/5+t) is at least one half. Every coordinate of z has mass at least μ/2≥1/(2M). The compact bound therefore gives g(z)≥Gₖ(μ).

The least half energy changes by at most half the total variation distance. Clip a minimizing half to the new capacities and refill the deficit. The mass moved is at most t and the marginal costs throughout this transfer lie in [0,1/2]. Hence β(w)≤1/50−Gₖ(μ)/100+t/2, giving the stated strict saving even at the lower endpoint. For α>2/5 use Razborov's independent-set inequality up to α=1/2, and the independent half thereafter. [Razborov, Theorem 3.6](https://arxiv.org/abs/2104.09406)
