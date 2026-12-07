# Two incommensurate dilations detect full-gap oscillation on every large grid

Let A be an infinite ordinary B₃ set and suppose its lower cubic counting density is positive. Let G(x) count every positive difference up to x, including differences with both endpoints beyond x. Set f(t)=e^(−2t/3)G(exp t). For fixed r,s>1 with log r/log s irrational, put a=log r, b=log s. There are c>0, K₀ and T₀ such that for every T≥T₀ and every K≥K₀, one of the two grid directions d∈{a,b} satisfies **both** estimates

    #{(i,j)∈[0,K)² : f(t+d)−f(t) ≥ c} ≥ cK²,
    #{(i,j)∈[0,K)² : f(t+d)−f(t) ≤−c} ≥ cK²,
    t = T+ia+jb,     i,j integers.

The chosen direction may depend on the grid. The grid starts at any physical scale exp(T). In particular one may take r=2,s=3. Vanishing average error at both dilations along any unbounded sequence of growing grids forces the original zero liminf. Even vanishing one-sided error, with the tested sign independently chosen in the two directions, suffices. The estimate concerns the entire positive gap spectrum of the row.

A single sufficiently small logarithmic step has its own conclusion. For constants B,w,c>0, every sufficiently late interval [T,T+B] and every 0<h≤w satisfy

    ∫_[T,T+B] (f(t+h)−f(t))_+ dt ≥ ch,
    ∫_[T,T+B] (f(t+h)−f(t))_− dt ≥ ch,

where the negative part is nonnegative. The measure on which f(t+h)−f(t)≤−c'h is at least c'. The measure on which it is ≥c'h is at least c'h/(h+exp(−T))^(2/3), in particular at least c''h^(1/3) if exp(−T)≤h. Constants here depend only on the row bounds and may decrease from line to line. The first two estimates remain uniform for arbitrarily small h even on a single late interval.

## Inputs and finite transfer

The translated gap bound gives |G(y)−G(x)|≤C(|y−x|+1)^(2/3). The centered bounds keep m≤f(t)≤M at all late times. These are checked with the actual upstream B₃ condition in the [original counterexample dichotomy](receipts/two-sided-gap-price-kernel.json). Consequently for t large and 0≤u≤1,

    |f(t+u)−f(t)| ≤ C'(u+exp(−t))^(2/3).

Indeed divide the physical translated bound by exp(2t/3); changing the normalizing factor costs at most O(u). Also f(t+h)−f(t)≥−M(1−exp(−2h/3)) by monotonicity of G. The exact anchor ledger Σ_(v∈A)[G(v+R)−G(v)]≤2R yields constants L,η>0 such that every late [T,T+L] contains ordered arguments giving an increase ≥η and ordered arguments giving a decrease ≥η. This established input and its quantitative proof are in [RegularGlobalGapObstruction.md](RegularGlobalGapObstruction.md).

Choose τ=ua+vb strictly positive and smaller than a fixed small continuity tolerance, with integers u,v. Such a τ exists by irrationality. Choose J so Jτ>L. Take an integer k>J(|u|+|v|)+2. The grid box with both indices between 0 and 2k contains all offsets (k+ju,k+jv), 0≤j≤J. Their arguments form a τ-mesh of a full interval of length L. Uniform continuity at this fixed tolerance implies two mesh values differ by at least η/2 in every sufficiently late box. A rectilinear grid path connects them in at most 4k edges inside the box, so one elementary edge has absolute jump ≥η/(8k). Translating the index square preserves the conclusion. Tiling a K by K grid by disjoint boxes (including their vertices) gives at least c₀K² elementary edges with this absolute jump. The last unused strips only change the constant for K sufficiently large.

Hence the total absolute jumps in at least one grid direction are ≥c₁K², counting all K² outgoing edges in that direction. Their signed sum telescopes along rows, with absolute value ≤2MK. Thus both signs carry total mass ≥c₁K²/3 in that same direction for large K. Since each jump is bounded by 2M, discarding jumps of size less than c₁/6 still leaves a fixed positive fraction of all K² starts in each sign. This proves the grid assertion. All constants are uniform in the starting T and in K once the row and clocks are fixed.

## Small steps and measurable sets of rises and falls

Fix a continuity width w so that perturbations by at most 3w change f by less than η/8 at sufficiently late times. On [T,T+L] take u<v with f(v)−f(u)≥η. Then v−u>3w. Choose the positive integer k nearest to (v−u)/h, with h≤w. For 0≤s≤w the difference f(u+s+kh)−f(u+s) is at least η/2. Telescoping over k positive parts and integrating in s gives

    wη/2 ≤ k ∫_[T,T+L+3w] (f(t+h)−f(t))_+ dt.

Here each of the k integration intervals lies in the displayed interval, regardless of how they overlap. As k≤(L+w)/h this proves the lower bound. Apply the same argument to the ordered decrease. Negative jumps are bounded above in magnitude by a constant times h, and the corresponding magnitude bound for positive jumps is C(h+exp(−T))^(2/3). Removing changes below a sufficiently small threshold c'h from each signed integral gives the measure assertions.

## What a single macroscopic clock can miss

For any one step a>0 a positive nonconstant smooth a-periodic f can be chosen so small in amplitude that x^(2/3)f(log x) is increasing. It has genuine uniform multiplicative-window oscillations and satisfies the modulus and the centered power comparability, but f(t+a)=f(t) identically. This example concerns those scalar inputs, without an assertion that such a profile is realized by B₃. Two independent clocks remove this periodic blind spot.

[TwoClockTransport.lean](TwoClockTransport.lean) checks the exact square-grid boundary identity and the conversion from total absolute increments to both signs. [Pinned Lean receipt](receipts/TwoClockTransport.verified.json). The transfer from real dilations to the mesh and the small-step integral are paper proofs. This gives conditional original conclusions and leaves unrestricted existence open.
