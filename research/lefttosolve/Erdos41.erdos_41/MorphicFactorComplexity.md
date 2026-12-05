# Growth and factor complexity of weak B₃ characteristic sequences

Write w(k)=1_A(k), F_A(m) for the number of distinct contiguous binary length-m factors in w, and A(N)=|A∩[0,N]|. Suppose A is six-distinct weak B₃. Two different restrictions hold:

* If w is morphic, then A(N)=O_A(1+N^(1/4)).
* If A(N)≥cN^(1/3) eventually for c>0, then F_A(m)≥c′m^(4/3) for every sufficiently large integer m.

Both apply in particular to ordinary B₃. The second statement applies to arbitrary infinite binary sequences, including ones outside the morphic class.

## Bounded repetitions in morphism images

Any fixed binary word containing at least three ones occurs at most four times in w. Five occurrence offsets and three fixed marked positions would give a 5×3 Minkowski sum wholly contained in A, forbidden by WeakMinkowskiClassification.md. Overlaps of occurrences cause no difficulty.

Take a nonerasing morphism σ prolonged on a, with σ(a)=au for u nonempty, and letter-to-letter coding τ into {0,1} such that w=τ(σ^ω(a)). Every morphic infinite word admits this presentation (Allouche and Shallit, *Automatic Sequences*, Theorem 7.7.1/Section 7.7). The fixed word before coding is a concatenation

    a · u · σ(u) · σ²(u) · ⋯ .

Every letter x occurring infinitely often in this fixed word has at most two marked positions in τ(σᵏ(x)), for each k≥0. The disjoint images of infinitely many occurrences under σᵏ would otherwise repeat one marked word at least five times. Disjoint nonempty images give different occurrence positions. All finitely occurring letters are confined to a fixed initial segment. Pick K so σᴷ(u) is beyond that segment. Every later layer σ^(K+j)(u) is thus the image of a fixed word all of whose letters have at most two marks in each iterate, and has at most 2|σᴷ(u)| marks. Write qₖ for the number of marked positions in layer k. It is a bounded integer linear recurrence: if M is the incidence matrix and v is the counting column of u, then qₖ equals a fixed row times Mᵏv. Cayley–Hamilton gives the recurrence. A bounded integer recurrence whose future is determined by a fixed number of previous terms is eventually periodic. If A is infinite, its period mean q is positive, giving ∑ₖ<ₜ qₖ=qt+O(1).

## Lengths of the layers

Here is a self-contained length dichotomy. Interpret ℓₖ=|σᵏ(u)| as the total number of k-edge walks from the multiset of letters in u in the integer directed multigraph of σ; restrict to reachable letters. If a strongly connected component has a vertex with two distinct internal outgoing edges (including parallel edges), close each edge to a return walk at the vertex. The two return walks can be repeated to equal lengths with distinct first edges. Binary choices of these equal-length returns give exponential growth along an arithmetic progression of lengths and hence of the cumulative word length. Nonerasure makes ℓₖ nondecreasing. The number of layers through position N is O(log N), so the bounded mark count per layer gives A(N)=O(log N). In fact A(N)∼(q/log ρ)log N for infinite A in this case. Here ρ>1 is the largest spectral radius of the reachable components. The incidence matrix bound gives ℓₖ≤C(k+1)^s ρᵏ by Jordan form. In a reachable component attaining ρ its positive Perron eigenvector shows that the total number of internal walks of every length k from an entrance vertex is at least cρᵏ: apply the adjacency matrix k times to the vector of ones, which dominates a positive multiple of that eigenvector. Appending a fixed entrance path supplies the same lower exponential bound for ℓₖ up to a constant. Thus a position in layer k has log N=k log ρ+O(log(k+2)) and differs by only O(1) marks from the completed layers.

Otherwise every cyclic component is a directed simple cycle; any remaining vertex is acyclic. Fix a path through the acyclic condensation graph, the connecting edges, the entrance and exit positions in each cycle, the starting letter, and the final letter. This gives finitely many walk types (including the choices of parallel connecting edges). Each path length within a type has the form h+∑dᵢrᵢ with rᵢ≥0 and dᵢ the visited cycle lengths, with exactly one walk for each compatible tuple. Thus ∑ℓₖzᵏ is a finite sum of rational functions zʰ∏(1−z^dᵢ)^(-1) with nonnegative integer coefficients in the sum. For a common multiple D of all dᵢ this gives eventual polynomial expressions on each residue class k mod D, by rewriting all denominators as powers of (1−zᴰ). Let d≥0 be the maximal degree. Its average leading coefficient a over the residue classes, including zero coefficients, is positive since the sequence is positive. Consequently

    ∑ₖ<ₜ ℓₖ ∼ (a/(d+1)) t^(d+1),       ℓₜ=O(tᵈ).

The fractional uncertainty from stopping inside one layer tends to zero, both in total physical length and in total number of marks for infinite A. In this case A(N)∼c₀ N^(1/(d+1)) for some c₀>0.

Finite weak packing gives A(N)=O(N^(1/3)) (for example WeakThreeGenericSignedRows.md and the finite bound in the same branch). This excludes d=0,1. The regular-growth exclusion for six-distinct weak sets in WeakThreeGenericSignedRows.md excludes d=2. For ordinary B₃ the latter exclusion is also Martin Helm's 1996 theorem, *On the Distribution of B₃-Sequences*, https://doi.org/10.1006/jnth.1996.0069 . Therefore d≥3 and the stated fourth-root upper bound follows. We make no sharpness claim for morphic indicators.

## A general lower bound on contiguous factor complexity

Use the finite signed-row bound of WeakThreeGenericSignedRows.md. For a finite prefix B=A∩[0,N], n=|B|, and 1≤m≤N with H=A(m)≥2, let P(m) count positive differences v−u≤m with u,v∈B (with multiplicity). Each pair can be completed by any x∈A∩[0,m] except possibly x=v to form the signed value v−u−x∈[−m,m]. The ordered signed bound, permitting x=u and removing cancellations at v, gives

    (H−1)P(m) ≤ 6(2m+1)+1603n².                       (1)

For ordinary B₃ the representation bound two on the diagonal-permitted noncancelled ordered signed triples gives (H−1)P(m)≤2(2m+1). The weaker uniform inequality (1) suffices for both cases.

Assume now A(N)≥cN^(1/3) for all large N. Fix a sufficiently small constant ε>0 and put N=⌊ε m^(3/2)⌋. Then c₁√m≤n≤C√m by the lower assumption and finite upper packing. In the ordered list a₁<⋯<aₙ, the sum of all two-step spans aᵢ₊₂−aᵢ is at most 2N. At most 4N/m spans exceed m/2. Choose ε small relative to c so that 4N/m≤n/4 eventually. Excluding aᵢ<m costs another O(m^(1/3)) by finite upper packing. Thus at least a fixed positive multiple of n consecutive triples start at aᵢ≥m and have span ≤m/2.

For each such triple there are at least m/2 integer windows of m consecutive sites containing all three, with nonnegative starts. Counting incidences gives at least c₂nm. Let Z be the set of these starting indices. Let M_s count points of the finite prefix B in [s,s+m−1]. Each window contains at most M_s selected triples, since distinct triples have distinct first vertices. Counting single occurrences and pairs gives

    ∑ₛ M_s² ≤ m n+2m P(m).

By (1), n²=O(m), and H≥cm^(1/3), one has P(m)=O(m^(2/3)). Cauchy–Schwarz now gives

    |Z| ≥ (c₂ n m)² / (mn+2mP(m)) ≥ c₃ m^(4/3).

Every length-m binary factor at a start in Z contains three marked positions, even for windows extending beyond N. Each such factor occurs at most four times in the entire infinite sequence, as proved above. Dividing by four proves the factor bound. Thus liminf F_A(m)/m^(4/3)=0 already implies the requested Erdős 41 conclusion for this class of indicator sequences. Neither argument constrains the complexity of an unrestricted candidate a priori.

For the nonerasing-presentation theorem see J.-P. Allouche and J. Shallit, *Automatic Sequences*, §7.7, or the discussion in R. Devyatov, *On Subword Complexity of Morphic Sequences*, https://users.mccme.ru/deviatov/publications/sequence-full/v10/sequence-full.v10.pdf .
