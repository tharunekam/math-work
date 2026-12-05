# How often a perfect difference set realizes a gap near the origin

Write `A(x)=|A∩[0,x]|`. In a perfect difference set of nonnegative integers, each positive gap `n` has a unique larger endpoint `aₙ`. For `C≥1` write `E_C={n:aₙ≤Cn}`. All logarithms below are natural.

**Universal moment.** Every perfect difference set satisfies
```
Σ_{X≤n≤X²} 1/aₙ = O(1),            Σ_{n≤X} 1/aₙ = O(log log(3X)).
```
The constants are absolute. Consequently, for every positive function `ψ(n)=o(log n)`, the gaps with `aₙ≤nψ(n)` have logarithmic density zero.

**Generic oscillation.** In the closed space of all integer Sidon sets with the finite-initial-segment topology, a dense Gδ consists of perfect difference sets with the following properties.

* For every real `C>1`, the upper natural density of `E_C` is at least `(1−1/√C)/9`. For `C≥2` it is also at least `1−√((3C−4)/(C(C−1)))`.
* On the same set, for **every** function `ψ(n)→∞`, the gaps with `aₙ≤nψ(n)` have upper natural density one.
* For any prescribed countable family of finite real-valued envelopes `hᵢ(n)`, one can simultaneously require the gaps with `aₙ≤hᵢ(n)` to have lower natural and lower logarithmic densities zero.
* For every α>0, the upper logarithmic density of gaps with `aₙ≤n^(1+α)` is at least `α/(1+α)`.
* The upper limit of the quadratic-window reciprocal moment in the first display is at least `1−log 2`.

In particular, for `ψ(n)→∞` with `ψ(n)=o(log n)`, the same generic sets have upper natural density one and logarithmic density zero for the fast gaps. All assertions persist in every nonempty exact-prefix cylinder. They can be imposed on the sets realizing the simultaneous local Sidon peaks in the companion construction. [Generic template completion](GENERIC-TEMPLATE-COMPLETION.md)

## A finite obstruction for each fixed linear ratio

Every perfect difference set satisfies the strict universal bound
```
upper natural density(E_C) ≤ 1 − 1/[3(C+1)²]  for every fixed C≥1.
```
Consequently, for a nondecreasing positive gauge ψ, existence of a perfect difference set with upper natural density one for the gaps with aₙ≤nψ(n) is **equivalent** to ψ(n)→∞. All diverging gauges work on the same generic set. The upper bound quantifies the positive proportion of late gaps forced by a fixed linear ceiling.

Here is a finite translation argument. Let N,h be positive integers, retain only A's M marks in [0,CN], and define f(x)=h⁻¹Σₐ1_[a,a+h)(x). Its support lies in [0,T] with T=CN+h. Distinct positive integer differences and the triangular overlap integral give ∥f∥₂²≤1+(M−1)/h. Put U=N+h. Every realized fast gap with h≤d≤N contributes its whole unit of integral to ∫₀ᵁ⟨f,Tₜf⟩dt, where Tₜ translates by t. This follows from the triangular convolution of the two uniform intervals, whose support is [d−h,d+h] and area is one. There are at most h smaller positive gaps.

For t>0, m=⌊T/t⌋+1 makes f and Tₘₜf disjoint. Telescoping gives √2∥f∥₂≤m∥f−Tₜf∥₂, hence ⟨f,Tₜf⟩≤(1−[t/(T+t)]²)∥f∥₂². Consequently
```
|E_C∩[1,N]| ≤ h + (U − U³/[3(T+U)²]) (1+(M−1)/h).
```
Here ∫₀ᵁ[t/(T+t)]²dt≥U³/[3(T+U)²]. For fixed C, the elementary Sidon bound is M=O_C(√N). Taking h=⌈N^{3/4}⌉ gives the claimed upper density. There is also a fully discrete version. Write T=⌊CN⌋+h−1, U=N+h−1, and w(z)=|A∩[z−h+1,z]∩[0,CN]|. The triangular budget gives Σw²≤hM+h(h−1). Translate the support by m t where m=⌊T/t⌋+1, to handle a possible mark at zero. Summing the autocorrelation bound at t=1,…,U gives
```
|E_C∩[1,N]| ≤ h−1 +(1+(M−1)/h) (U−U(U+1)(2U+1)/(6(T+U)²)).
```
Every target gap d∈[h,N] supplies h² to that sum over shifts and ≤h−1 earlier positive gaps remain. This argument is a consequence of the finite common-difference budget. [Translation and overlap estimates](../peak-tradeoff/CONTINUOUS-WINDOW-MOMENT.md)

## The universal estimate

The translated-window difference estimate and Hardy's inequality give `∫_X^{X³} A(t)²dt/t²=O(1)` uniformly for Sidon sets, for sufficiently large `X`. One may partition at the successive fixed powers `X, X^{3/2}, X^{9/4}, X³`. Each interval has upper endpoint bounded by the lower endpoint to a power strictly below two. The elementary finite Sidon bound `A(t)=O(√t)` is uniform as well. [Derivation of the integral estimate](../peak-tradeoff/CONTINUOUS-WINDOW-MOMENT.md) · [O'Bryant on short differences](https://arxiv.org/abs/2606.28651)

There are at most `A(a)` pairs with larger endpoint `a`. At a positive mark `a`, the increment of `A(a)²` is `2A(a)−1`. Partial summation therefore gives
```
Σ_{a∈A, X≤a≤X³} A(a)/a  ≪  1 + ∫_X^{X³} A(t)²dt/t² = O(1).
```
The upper boundary term is `O(1)` by the finite Sidon bound, and its corresponding unweighted sum `Σ_{a∈A, a≥1}1/a` is bounded by partial summation of the same finite bound. In the desired gap range, the remaining terms have `aₙ>X³`; there are at most `X²` such terms, contributing at most `1/X`. This proves the local assertion. Summing along successive squarings proves the global assertion.

On `X≤n≤X²`, let `C_X=max(1,sup ψ(n))` over this finite range. The sum of `1/n` for fast gaps is at most `C_X` times the local reciprocal moment, hence `o(log X)` if `ψ(n)=o(log n)`. The same succession of square windows gives `o(log X)` through arbitrary endpoints by bounding the final partial window by the complete one. This universal distributional assertion uses no hypothesis about the frequency of dense prefixes.

## A finite random cut

Fix an odd prime `p`, `M=p(p−1)`, and a primitive root `g` modulo `p`. The cyclic Ruzsa set has coordinates `(i,gⁱ)` in `ℤ/(p−1)×ℤ/p ≅ ℤ/M`. Every difference with both coordinates nonzero has a unique ordered representation: fix its first coordinate `d`, and its second then fixes the unique nonzero `gʲ` through `gʲ(gᵈ−1)`. All other nonzero differences are absent. The ruler has `p−1` marks. [Ruzsa](https://doi.org/10.4064/aa-65-3-259-282)

Choose a uniform cyclic translate and use least nonnegative representatives. For each `1≤d<M` divisible by neither `p` nor `p−1`, and each `d≤y<M`, the probability that this cut realizes the ordinary pair `(y−d,y)` is exactly `1/M`. There are only `O(p)` exceptional values of `d`. Passing from the modular set to its least representatives gives an ordinary Sidon ruler. Its subsets retain this property.

A finite prefix specifies all marks through a cutoff `B`; let its occupied marks be `F`. For each positive gap of `F`, remove at most one endpoint of its unique realization in the new ruler. At most `K=binom(|F|,2)` marks are removed, losing at most `K(p−2)` distinct represented differences. This is `o(M)` for the fixed prefix. For the first construction add `u=M+2B+1` to every remaining mark. Old-old, mixed, and new-new sums then occupy three separated ranges, and a collision within the mixed range would repeat a deleted old gap. The result extends the exact prefix. [Finite-block gluing](TWO-STRIDES.md)

## Fixed ratios and diverging gauges

Take a horizon `N=⌊tM⌋` with fixed `0<t≤1`. In scaled coordinates `s=d/M`, `z=y/M`, a represented positive gap is fast if `s≤z≤1` and `u/M+z≤Cs`. Averaging over cuts and dividing by `M` gives the area under
```
P_C(s) = max(0, min(1,Cs−1)−s).
```
The Riemann-sum error, the `O(p)` absent modular classes, and the finite deletion are all `o(M)` before normalization. At least one cut attains the average. For `C≥2` and `t≥2/C`, integrating yields
```
(1/t) ∫₀ᵗ P_C(s) ds = 1 − t/2 − [2/C−1/(2(C−1))]/t.
```
Taking `t=√((3C−4)/(C(C−1)))`, which lies in `[2/C,1]`, proves the second lower bound.

To get positive density for every `C>1`, keep the ruler in its original coordinates. Fix small `δ>0`, choose an integer period `L` with `B/L<δ`, and retain only those marks with residue in `((1/3+δ)L,(2/3−δ)L)`. Increase `L` so that every retained mark exceeds `2B`. The residues of the sums of two retained marks are in the complement of the possible mixed-sum residues, even after adding a prefix mark. Old-old sums are below every retained mark. Deleting old-gap collisions as before makes the union Sidon.

For fixed `L`, the periodic condition on each of `x=y−d` and `y` has asymptotic joint density `α²` in each polygon scaled by `M`, where `α` is the fraction of the admissible residues modulo `L`. This follows by tiling with complete `L×L` squares in the integral `(x,y)` coordinates; the boundary contains `O_L(M)` points. The cut identity gives expectation `α²` times the area for `s≤z≤min(1,Cs)`. Omitting modularly absent difference classes contributes only `O(p)` to the expected pair count. For `t≥1/C`, the area divided by `t` is `1−t/2−1/(2Ct)`. Set `t=1/√C`, then choose `δ↓0` and `L` so that `α→1/3`. This proves the first bound. When `C=1` the fast gaps correspond to marks paired with zero, and have natural density zero.

For each positive rational accuracy, integer starting horizon and rational `C>1`, demanding a finite set of enough fast witnesses by some later horizon is an open dense condition by these constructions. Monotonicity in `C` and continuity of the bounds extend them to all real `C>1`. Intersect also the open dense conditions realizing each gap. The lower bound at fixed `C` tends to one as `C→∞`. For any diverging `ψ`, the inclusion `E_C⊆{n:aₙ≤nψ(n)}` holds outside a finite set. This proves upper density one simultaneously for all such `ψ`.

For any prescribed `h` and any current finite prefix `F`, choose large `N` and specify silence through `max(B,⌈max_{n≤N} h(n)⌉)`. Only differences of the old marks can now have `aₙ≤h(n)` for `n≤N`. There are at most `K` of them, with harmonic mass at most `1+log(max(1,K))`. Taking the resulting open dense conditions over all accuracies, horizons and the specified countable list proves the lower-density assertion.

## Arbitrarily long runs with a prescribed small lower endpoint

For any prescribed function h(n)→∞, a generic perfect difference set contains arbitrarily long consecutive runs of gaps with aₙ−n≤h(n). The starting gap can be restricted to any prescribed infinite subset of the positive integers; any countable list of such functions and starting sets is allowed. For h=o(n) the fast gaps have ordinary natural density zero for *every* perfect difference set. The generic sets nevertheless have upper Banach density one for those gaps. For bounded h the upper Banach density is zero for every ruler.

To see openness and density for a run of r gaps, fix a cylinder through B with old marks F. Choose an integer L>2max(B,r). For i=0,…,r−1 insert xᵢ=L·4ⁱ and yᵢ=n+xᵢ+i. Choose n in the required starting set so large that n>2(max xᵢ+r+B) and h(n+i)≥max xᵢ throughout the run. Each unordered sum reveals the number of upper marks yᵢ by division by n. The residual has a base-L quotient of the form Σ4ⁱ, with one term per indexed mark, and remainder less than L (each old mark or index residue is at most max(B,r)). Uniqueness of the base-4 digits recovers the unordered indices and their multiplicities, including doubles. Two old marks use Sidonicity of F. With one indexed mark, the number of upper marks specifies its type and the remainder gives the old mark. With two indexed marks, only a mixed lower/upper pair could have an ambiguous assignment. Its remainder is precisely the upper mark's index. Hence every sum is unique, and the finite extension witnesses all r requested gaps. Countable intersection gives the result. Positive-density bounds in the earlier sections constrain counts starting at zero, whereas these runs may start arbitrarily far away.

For h=o(n), put H_N=max(0,max_{n≤N} h(n)). Every qualifying gap through N uses a lower mark at most H_N=o(N) and an upper mark at most N+H_N. The elementary finite Sidon bound gives at most O(√(H_N+1)√(N+H_N+1))=o(N) such pairs. For fixed bounded h, on any interval of length T and for each eligible lower mark there are O(√T+1) possible upper marks by the same interval bound. Summing over the finitely many lower marks yields the upper Banach density zero assertion.

The order of the quantifiers for additive h is sharp. Fix any perfect ruler A and an integer B. There are at most |A∩[0,B]|³ starting indices for which all three consecutive gaps can use lower endpoints at most B. For a fixed triple x₀,x₁,x₂ of possible lower marks, the upper marks must be n+xᵢ+i. If all three offsets xᵢ+i coincide, the lower marks form three consecutive integers in A, contradicting Sidonicity. Otherwise a fixed nonzero difference between two upper marks determines their ordered endpoints uniquely, and so determines n. Choose increasing thresholds Tⱼ, with spacings at least three, past the last such triple for B=j+1. Defining h(n)=j on [Tⱼ,Tⱼ₊₁) gives a divergent additive gauge for which no sufficiently late three-consecutive run exists on this A.

## Polynomial gauges and logarithmic density

Fix `α>0` and take the far-translated cut. All represented gaps `d≥D₀=⌈(3M)^{1/(1+α)}⌉` automatically have upper endpoint at most `d^(1+α)`, for large `M`. For `D₀≤d<M`, missing modular residue classes have harmonic mass `O(log M/p)`. The expected harmonic mass lost at the cut itself is at most `Σ_{D₀≤d<M}(d/M)/d≤1`. Consequently some cut retains at least `log(M/D₀)−O(1)` harmonic mass before deletion.

For each deleted mark, the Sidon bound in the two distance intervals `D≤|x−y|<2D` counts `O(√D)` partners. Its total harmonic loss over `d≥D₀` is `O(1/√D₀)` by dyadic summation. The prefix is fixed, so the total additional loss is `o(1)`. Divide by `log M`, impose the resulting open conditions for rational α>0 and extend by monotonicity. This gives the indicated lower bound for upper logarithmic density. The interval-count argument also handles exponents above one, where counting all deleted pairs without their weights would give insufficient control.

## A positive lower limit along selected windows

In the first, far-translated construction, sum `1/(u+y)` over ordinary represented gaps `√M+1≤d<M`. Averaging over cuts gives
```
(1/M) Σ_{y<M} y/(u+y) + o(1)  →  ∫₀¹ z/(1+z) dz = 1−log 2.
```
Indeed, there are at most `O(√M+p)` excluded small gaps and modularly absent classes together, each contributing at most `1/u`. Deletion loses at most `K(p−2)/u=o(1)`. With `X=⌈√M⌉` each counted gap belongs to `[X,X²]`. The lower bound is witnessed by finitely many pairs and can be included in the same countable Baire intersection. In particular the uniform quadratic-window moment estimate has the correct order of magnitude.

## Global sharpness of the reciprocal order

There is a single perfect difference set through any prescribed exact finite prefix for which
```
liminf_{N→∞} (Σ_{n≤N}1/aₙ) / log log N ≥ (1−log 2)/log 2.
```
Thus the order O(log log N) is attained globally. Fix a sufficiently large initial odd prime. After the block at scale Mⱼ=pⱼ(pⱼ−1), choose pⱼ₊₁ between j²Mⱼ and 2j²Mⱼ by Bertrand's postulate, increasing the first finite choices if needed. Before gluing the next block, fill the positive difference j if missing by adding two marks x,x+j with x>2B+j+1, where B is the old cutoff. Take the smallest such x; the two new marks then increase the old cutoff only to O(B+j).

The number of existing marks at the next gluing is O(pⱼ) because the prime scales grow at least quadratically. The old maximum is O(Mⱼ), by the far-translate prescription and the intervening small gap repair. In particular the next translation satisfies u/Mⱼ₊₁→1. At most K=O(Mⱼ) marks are deleted from the new template. The reciprocal contribution lost is at most K(pⱼ₊₁−2)/u=O(1/j²). The small-gap, missing-residue, and Riemann-sum terms still tend to zero. Each scale therefore adds at least 1−log 2−o(1) to the sum in the window [⌈√Mⱼ₊₁⌉,Mⱼ₊₁]. These windows are disjoint since √Mⱼ₊₁>Mⱼ eventually. All contributing pairs are retained permanently, and the scheduled gap repairs make the union perfect.

Writing Lⱼ=log Mⱼ gives Lⱼ₊₁=2Lⱼ+4log j+O(1), so Lⱼ/2ʲ tends to a finite positive limit. Hence log log Mⱼ=j log 2+O(1). Sum the contributions and use monotonicity between successive Mⱼ to obtain the displayed liminf. Complete silence stages from the generic argument are unnecessary for this particular construction.

Erdős 1194 asks how large endpoints **must** get. Lev's greedy construction gives a cubic pointwise upper bound. Schulzee reported a Lean proof of the stronger uniform aₙ ≪ n³/log n in November 2026. [Source and theorem](https://github.com/google-deepmind/formal-conjectures/issues/8681). The problem discussion records lower bounds of nearly quadratic order attained infinitely often, including Lech Mazur's formalized logarithmic refinement. Cilleruelo and Nathanson transfer anchored mark-count bounds to perfect difference sets. These are different quantitative statements from the natural- and logarithmic-density estimates for fast representations above. A targeted source search did not establish priority for those estimates. [Erdős 1194 and discussion](https://www.erdosproblems.com/forum/thread/1194) · [Cilleruelo and Nathanson](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf)

The accompanying exact replay checked all 948 cyclic cuts for seven odd primes through 19, all 100,968 admissible gap/endpoint pairs, both prefix gluings, the two finite count formulas at five rational ratios, and the endpoint histogram for reciprocal averaging. [Integer verifier](verify_gap_frequency.py)

An independent exact program checked all 728 tagged prefix/run instances over prefixes in [0,7] and run lengths through eight, and 133,344 discrete fixed-ratio inequalities, including sets containing zero. [Run and shift verifier](verify_gap_runs.py)
