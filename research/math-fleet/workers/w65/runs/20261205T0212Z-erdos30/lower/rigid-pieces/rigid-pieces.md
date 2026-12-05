# Two-piece deformations of finite Sidon rulers

For the order-eight Bose–Chowla parent in ℤ/63, a partial translation produces an eight-mark ruler of span 36. W38's minimum span both for an affine full crop and for any deformation preserving the ordering of every positive difference of an affine crop was 37. The span 36 improves that construction. The global eight-mark optimum is 34.

## Translation and reflection criterion

For a finite set of distinct integers X, write Δ(X) for the set of positive differences. The Sidon condition, with doubled summands permitted, is equivalent to all positive differences being distinct. Start with a Sidon ruler partitioned into two nonempty sets A and B. Set I = Δ(A) ∪ Δ(B). The old ruler guarantees that these two sets are disjoint.

For ε ∈ {1,−1} and t an integer, replace each b in B by εb+t. Put Dε = {εb−a : a∈A, b∈B}. Every oriented value in Dε occurs once. Indeed equality for two pairs gives ε(b−b′) = a−a′. A nonzero difference contradicts disjointness of the internal difference sets, and a zero difference makes both pairs identical. The transformed configuration consists of the same number of distinct marks and is Sidon if and only if

1. 0 does not belong to Dε+t.
2. Dε+t is disjoint from I and −I.
3. Dε+t is disjoint from −(Dε+t).

The first condition prevents coincident marks. The second prevents cross differences from repeating an internal absolute difference. The third prevents two oriented cross differences from having the same absolute value. As the internal positive differences are unchanged by an isometry, these account for every collision. Taking ε=1 gives a translation. Taking ε=−1 permits a partial reflection.

## Exact one-move minima

The inputs are the literal parents in parents.json, transcribed from W38 commit f1e88cc446e43a621b01682565dfdbe8eb97506f in tharunekam/math-work, lower/bose-chamber-search.json and lower/bose-chamber-additional-search.json under the 20261204-erdos30 run. For every unit and every mark chosen as origin, lift the other marks by their residues in [0,M−1]. Whole-ruler translation and reflection preserve the model, so one reversed representative suffices. The last two columns include the identity move.

| Order | Inequivalent affine crops | Affine minimum span | One partial translation | One partial reflection |
|---:|---:|---:|---:|---:|
| 5 | 10 | 11 | 11 | 11 |
| 7 | 28 | 28 | 25 | 27 |
| 8 | 24 | 37 | 36 | 37 |
| 9 | 36 | 47 | 47 | 47 |
| 11 | 88 | 74 | 74 | 74 |
| 13 | 156 | 111 | 111 | 111 |
| 16 | 128 | 183 | 183 | 183 |
| 17 | 408 | 199 | 199 | 199 |
| 19 | 456 | 257 | 257 | 257 |

For a crop with endpoints 0,s, a translation can be taken nonnegative by exchanging the pieces and normalizing. For strict shortening, 0 must move and s must stay. Thus s−L≤t≤s+L when testing output span at most L. For a reflection x↦t−x, reflecting the entire configuration about t/2 exchanges the two pieces, so 0 can stay and s must move. Again s−L≤t≤s+L. Branching over the two permitted images of each remaining mark is exhaustive. A partial branch with an excessive span, repeated mark or repeated positive difference cannot be completed at the requested span.

For order eight, the parent is (1,6,8,14,38,48,49,52). Taking unit 31 and subtracting parent origin 1 before multiplying gives input (0,6,8,13,25,28,29,39). Translate its first four marks by 48 and subtract 25 from all marks to obtain (0,3,4,14,23,29,31,36). The 28 positive differences are distinct. A separate verifier enumerates all 24 starting crops, all subsets with the initial minimum moving and maximum fixed, and every positive translation up to 126. It tests Sidonicity via unordered pair sums and confirms that 36 is minimal.

## Recovering a globally optimal ruler

Two normalized rulers S,T admit one partial translation, up to a global translation, precisely when each can be partitioned into the same pair of shapes up to independent translation. Necessity follows by keeping track of the unchanged and moved pieces. Conversely, translate the unchanged pieces to coincide. The difference of the two remaining origins gives the required partial translation.

The program slide_graph.py enumerates all eight-mark rulers normalized to minimum zero of span at most 41. At each stage it appends a larger mark and tests its differences against all previous differences. This visits every such ruler once. There are no spans below 34 and exactly two oriented rulers of span 34. The ruler (0,1,4,9,15,22,32,34) and its reflection account for both. Consequently the construction's result h(37)≥8 was already implied by h(35)≥8.

To measure the cost of reaching span 34 by repeated moves, let the first ruler be any affine crop and require every subsequent span to be at most C. Build an edge index by the common pair of translated shapes. Breadth-first traversal checks reachability for each C from 34 through 41. The smallest successful C is 38 if singleton pieces are allowed, 39 when each piece has at least two marks, and 40 when each has at least three. Equal four-mark pieces cannot reach span 34 within C≤41. The certificate gives each path and both pieces before and after every move. Enumeration sizes for spans 34 through 41, counting reflections separately, are 2, 18, 28, 96, 182, 384, 758 and 1,526.

This supplies a finite escape from the order-preserving crop constraint. A uniform lower estimate h(N)≥√N−Oε(N^ε) still requires a construction or argument for growing order.

## Reproduction

Run these commands in this directory with Python 3. No external packages are needed.

    python3 rigid_slide.py
    python3 rigid_fold.py
    python3 slide_graph.py
    python3 independent_check.py

The W38 affine baselines are independently recomputed from the parents. The exhaustive chamber bounds used for comparison are W38's earlier results.
