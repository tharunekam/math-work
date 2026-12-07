# Exponential scarcity of long approximate paths in a digit subalphabet

Let F be any finite integer B_h row of diameter V≥1, h≥2. Fix an integer d≥2, a finite integer alphabet S and a nonempty subalphabet Z⊆S whose radix-d attractor misses an interval modulo one. Translate Z,S by the same integer before applying the attractor test so 0∈Z. Allow arbitrary real b,λ and error radius E≥0. An admissible step x→y of type z∈S, with x,y∈F, obeys

    |d x−y−b−λ z|≤E .

Different routes can share vertices, branch freely or repeat a cycle. Count a source once if it admits any suitable path. Let m≥1 be a fixed digit-block length giving the ordinary h-sum collision lower bound (γ/d^m)^k on any law on k blocks of Z-words, for some γ>1. Such m,γ exist by [DigitMaskLogarithmicDeficit.md](DigitMaskLogarithmicDeficit.md); at rank three and ternary Z={0,1} one may take m=6 and γ=1.017 by [SixDigitCollisionThreshold.md](SixDigitCollisionThreshold.md).

There are θ>0 and C,η>0, depending only on h,d,S,Z and the chosen certificate, such that for every k≥1 the number of sources admitting an mk-edge path with at most θk edges outside Z is at most

    C · (V+(1+E)d^(mk))^(1/h) · γ^(−k/(2h)).              (1)

In particular put W=V/(1+E). When W≥d^m, choose k=floor(log_(d^m) W). Apart from at most C V^(1/h) W^(−η) sources, every such mk-step path is forced to make a fixed positive proportion of excursions out of Z, or no such path exists. Here η=log(γ)/(2hm log d). If V≤D N^h, N=|F|, and E≤V^(1−α) for some α>0, the exceptional source count is O_(D,α)(N^(1−α hη)). Neither a fixed permutation nor a matching or even a single-valued map is required.

## Proof with the full exceptional-block count

Write H=d^m. From each counted source choose one witnessing path. Call a block of m consecutive steps bad if it contains a digit outside Z. There are at most θk bad blocks. For each b₀≤θk, fix the set of its b₀ bad block positions and the full ordered S-word inside every bad block. There are at most binom(k,b₀)|S|^(mb₀) classes with that b₀. In one nonempty class of M sources, choose a uniform source with its fixed path. The joint distribution of the remaining k−b₀ good block values is supported on (E_m(Z))^(k−b₀). For two independent h-tuples from the class, the probability that the h-sums of all good block values coincide is ≥(γ/H)^(k−b₀). The sums in every fixed block coincide automatically.

The mk-step affine equations then cancel the complete digit-label term exactly, even if λ=0 or different words have the same numerical value. The terminal row sums range over an interval of length hV. Each path contributes initial-position error ≤E/(d−1) after dividing its composed equation by d^(mk). Hence the two initial h-sums differ by at most hV/H^k+2hE/(d−1). Conditional on the first tuple, the second tuple has at most h! representations per possible integer sum. The resulting comparison gives

    M ≤ [h!(2hV+(1+4hE/(d−1))H^k)]^(1/h)
        · γ^(−k/h) (γ/H)^(b₀/h).

Summing the full classes proves the explicit bound with the additional factor

    Σ_(b₀≤θk) binom(k,b₀) (|S|^m (γ/H)^(1/h))^b₀ .

The collision lower bound already implies γ≤H. Choose 0<θ<1/2 with binary entropy H₂(θ)+θ m log(max(1,|S|))≤(log γ)/(2h). The binomial estimate Σ_(b≤θk) binom(k,b)≤exp(k H₂(θ)) proves (1), with a constant accounting only for the displayed h factors. If every edge is in Z, take b₀=0 and obtain the stronger factor γ^(−k/h).

For the polynomial count under a bounded price, ordinary sum packing gives V≳_h N^h for large N, since binom(N+h−1,h)≤hV+1. Thus W≳ V^α and the stated N exponent follows. In the exact case, a directed cycle using only Z can be repeated indefinitely, so all sites belonging to any such cycles together are O(V^(1/h−log(γ)/(hm log d))). This also counts every source whose reachable component contains a Z-only cycle via a Z-only path. Shared tails and multiple witnesses do not affect the estimate.

This is a quantitative restriction on one affine reachability relation in a finite row. It does not exclude unrestricted infinite cubically bounded B₃ rows.

