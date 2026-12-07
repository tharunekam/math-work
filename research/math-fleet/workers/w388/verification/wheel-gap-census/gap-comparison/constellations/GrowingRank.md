# Growing-rank gap words and the covering height

Let P(x) be the primorial through x. In the ordinary increasing list of its reduced residues from 1 through P(x)−1, let C_{k+1}(x) count distinct words of k successive gaps. Equivalently each word is the increasing list of its k positive offsets from its first unit. Let Y(x) denote the registered Erdős 687 maximum fully covered interval length. All logarithms below are natural.

Fix 0<κ<1/2, 0<ε<1−2κ, and 0<α<1<β. Put k=⌊x^κ⌋. For sufficiently large x the estimates in this note give

    min(Y(⌊αx⌋), x^(2−2κ−ε)) ≪ k log k · C_{k+1}(x)^(1/k) ≪ Y(⌈βx⌉).

The constants may depend on the displayed fixed parameters. The lower cutoff can instead be ⌊x(1−log^(−B)x)⌋ and the upper cutoff ⌈x(1+log^(−B)x)⌉ for every fixed B>0. The exact growing normalization comes from preserving a common first unit in the lower count and counting all possible small-prime phases in the upper count. This is a paper deduction using the classical one-dimensional linear sieve, not a kernel verification of its analytic hypotheses. No explicit matching order for Y is supplied.

## The upper bound from the span and its permitted phases

Write z for the upper cutoff. Each word has k−1 internal units strictly between its first and last positions. All other sites in the open interval were already covered. Choose k−1 distinct primes of (x,z], one for each internal unit, and assign its residue class to that unit. Translating the interval proves that the full span D satisfies D−1≤Y(z). The prime number theorem supplies enough fresh primes for each of the stated cutoffs.

Set H⁺=Y(z)+1 and Q=∏_{p≤k}p. Relative to the first physical unit a, every positive offset d appearing in its word satisfies (a+d,Q)=1. There are at most φ(Q) possible classes a mod Q, which is at most exp(O(k)) by Chebyshev. For every r mod Q, the number M_r of eligible d≤H⁺ is O(H⁺/log k) uniformly. Indeed the one-dimensional upper sieve to min(k,(H⁺)^(1/10)) has one omitted class at each prime and unit CRT rounding errors. H⁺≫x follows even from covering [2,⌊z⌋] by the zero residues, so the logarithm of that cutoff is comparable to log k. This argument also applies when k is a fixed positive power of log x. The exact finite inequality is

    C_{k+1}(x) ≤ Σ_{r mod Q, (r,Q)=1} binom(M_r,k).

Use binom(M,k)≤(eM/k)^k and take kth roots. This proves k log k · C_{k+1}(x)^(1/k) ≪ H⁺. The phase cost exp(O(k)) contributes only an absolute constant after taking the kth root.

## The lower bound with one fixed first mark

Let u be the lower cutoff, L=log x, and take H=⌊min(Y(u),x^(2−2κ−ε))⌋. Choose an actual old cover of [1,H]. Here H≫x by the same elementary cover. Set w=(H/x)(k+1)L^(B+6), using B=1 for the fixed fractional cutoffs. Then w>k+1 and w<u for large x. Uniformly in H,

    log H − 2 log w ≥ ε log x − O_B(loglog x).

A one-dimensional lower linear sieve applied to this genuine old phase vector gives ≫H/log w sites avoiding every row through w. Each squarefree modulus gives an arithmetic-progression counting error at most one. Choose the sieve level H^(1−δ) with δ sufficiently small in terms of ε,κ so that log(level)/log w≥2+c. If this parameter is large one may reduce the level to a fixed power of w still above two. The linear-sieve lower function is positive with fixed slack here. Its summed remainder is negligible by the level choice.

Charge a surviving mark t the sizes of all old rows p>w containing t, with upper size H/p+1. Summing over the surviving marks costs at most

    Σ_{w<p≤u} (H/p+1)^2 ≪ H²/w + H loglog x + x.

By averaging there is a single set A of ≫H/log w marks of individual cost ≪(H/w+loglog x+x/H)log w. Thin by an absolute constant to make every two marks at least 3 apart. For any subset of at most k+1 such marks the total exposed stock is o(x/L^(B+1)), since (k+1)H log w/w≪x/L^(B+5) and the other contributions are O(k L loglog x). Reset each old row meeting the protected set to avoid it. All these rows have prime size >w>k+1. For each exposed nonmarked site e choose a distinct unused prime in (u,x] whose row through e avoids all marks. For any fixed mark d the nonzero integer e−d has at most O(1) divisors among these primes since |e−d|≤H≤x² and u≫x. Thus O(k) labels are unavailable per repair. The prime number theorem gives ≫x/L^(B+1) available labels. Remaining primes avoid all chosen marks. The repaired pattern has precisely the chosen marks as its holes in [1,H].

Fix the least element of A as first mark. Each k-subset of the remaining |A|−1 sites now supplies a different offset set and a different word, with no translation multiplicity. The gap of size 2 between P(x)−1 and P(x)+1 across the primorial seam is absent because every chosen pair was spaced by at least 3. All words therefore occur in the actual nonwrapping list. This proves

    C_{k+1}(x) ≥ binom(|A|−1,k) ≥ ((|A|−1)/k)^k.

Finally log w≍log k for polynomial k in the given height range, and |A|≫k. This yields the lower bound.

## Polylogarithmic ranks and transfer in both directions

Choose any fixed ν>0 and k=⌊(log x)^ν⌋ instead. For every fixed A>0 the same proof yields

    min(Y(u),x(log x)^A) ≪_{A,ν} k log k · C_{k+1}(x)^(1/k) ≪_ν Y(z).

Indeed w≤(log x)^(A+ν+B+7) and w≫k, so log w≍log k while the sieve now has ample slack below the square-root barrier. The mark and patch estimates continue to hold, including k=⌊log x⌋. The constants are uniform over the realized height within the cap.

Consequently, for positive nondecreasing F with bounded doubling and F(x)=O(x^(2−2κ−η)) for some η>0, the following statements are equivalent:

* Y(x)=Θ(F(x)).
* For k=⌊x^κ⌋, C_{k+1}(x)^(1/k)=Θ(F(x)/(k log k)).

For the polylogarithmic rank the same equivalence holds for every F(x)=O(x(log x)^A) with fixed A. For the converse choose a trial cap growing strictly faster than F. The lower inequality then bounds Y(αx) by O(F(x)) once the cap is excluded. The upper inequality gives the reverse bound on Y(βx), and bounded doubling handles the fixed changes in the argument. No assumption about monotonicity of C when k changes is required.

## Uniform occurrence in a short fraction of the period

At fixed α every word certified by an anchored subset above occurs in every physical block of length exp((α+o(1))x), with its entire span inside that block after adding at most H+O(1). Retain the old rows and the specifically assigned repair labels only. Their product Q* satisfies log Q*≤(α+o(1))x because o(x/log x) extra labels were assigned. A CRT translate a+jQ* already covers the original nonmarks. For each remaining prime αx<q≤x, at most k+1 classes in j would destroy a protected mark.

Here is the interval estimate for these last classes. Write a_q for the forbidden count, λ=Σ a_q/q=O_α((k+1)/log x), using the prime number theorem (or a Chebyshev count in this fixed band). All a_q/q=o(1), and the complete density V=∏(1−a_q/q) is at least exp(−2λ). Truncate inclusion–exclusion at an odd integer R with 16e(λ+1)≤R≤16e(λ+1)+2. The discarded density has absolute value at most Σ_{j>R}λ^j/j! < V/2, by comparison with a geometric series and j!≥(j/e)^j. In J consecutive integer indices a specified intersection of j prime events has at most ∏a_q unit rounding errors, one for each CRT class. All truncation rounding errors together are at most (2+(k+1)π(x))^(R+1). The odd Bonferroni truncation is a lower bound. Choosing J>2(2+(k+1)π(x))^(R+1)/V gives a valid translate in every such progression block. Its logarithm is O_α(k+log x)=o(x). Thus JQ* has the required size. This last deduction requires fixed α; pushing α→1 in the exponent does not give a nontrivial saving against the full period.

## Sources and finite replay

François Brunel's immutable manuscript already proves a single rich set of size ≫H loglog x/(log x)² at all covered trial heights H≪x²/(log x)², allowing every subset of size up to c x log x/√H to be planted separately. It also patches intermediate units to compare the total span with a consecutive-gap extremum. The density ≫H/log w here uses the strictly subquadratic cap and ordinary one-dimensional lower sieving. Holt and Rudd established exact recurrences for gap constellations in the Eratosthenes sieve. Derek Cannon Tucker's 2026 preprint studies CRT lifts and the locations of such gaps. The present result concerns the count of distinct words of growing rank at a given cutoff. No priority assertion is made.

[Brunel, rich-set theorem and preceding span discussion](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L9480-L9526) · [Holt–Rudd](https://arxiv.org/abs/1312.7569) · [Tucker](https://doi.org/10.5281/zenodo.22912558) · [Diamond–Halberstam, linear-sieve upper and lower bounds](https://doi.org/10.1017/CBO9780511542909).

The companion Node program enumerates the nonwrapping units by Euclid's algorithm and checks distinct offset and gap-string counts independently for 39 primorial/rank pairs. At P=17# and k=8 it finds 13,764 physical words. The exact phase-class sum gives 321,750 as an upper bound and an anchored ten-offset example supplies all 45 eight-subsets. The finite computation does not verify the sieve asymptotics. The fixed-rank Fourier and entropy arguments in GrowingWords.md address a different normalization when k is fixed. An independent review checked the two-scale span, the phase-vector cost, and subset realization. The fixed-anchor refinement removes the translation-count loss entirely.
