# Sharp superlinear growth of the balanced-palette width in a single row

BalancedPaletteCriticalWidth.md proves that W_*(T)/|T|→∞ uniformly over finite selections T from each fixed infinite ordinary B₃ set. The least recurrent width W_* is measured using the actual full positive difference set and equal anchor weights. The following construction shows that there is no universal divergent rate in that conclusion, even after an arbitrary finite B₃ prefix has been prescribed.

Let g(n) tend to infinity as slowly as desired. Every finite ordinary B₃ seed F⊂ℕ extends to an infinite ordinary B₃ set A with arbitrarily large even-cardinality selections |T|=2k such that

    W_*(T)=d(k−1) ≤ g(2k)·2k,

where d is fixed before choosing k at each step. Both the site count and the full positive-difference count can at the same time be eventually smaller than any prescribed positive divergent nondecreasing envelope.

## One finite extension

Given nonempty F, take d=1+max F. Choose any k≥2 and let B be a sufficiently large integer, for example B>6(kd+max F+1)+7. Set H=B^(k+1). For 1≤i≤k put

    l_i=B^i,           h_i=H+d i−B^i.

All new sites lie above the old seed. Their increasing order is the low sites in increasing i followed by the high sites in decreasing i. Therefore the sorted opposite pairs have sums H+di. Their interval has diameter d(k−1), exactly W_* by the critical-width theorem. Future B₃ extensions preserve the formula and the recurrent meaning of this width.

To verify B₃ for F∪T, compare two multisets of three entries. In the difference of their sums use the expression

    c + Σ_{i=1}^k (Δl_i−Δh_i) B^i + (Σ_i Δh_i) B^(k+1)=0.

Here Δl_i,Δh_i are the signed multiplicity differences. The constant c is the difference of the sums of the old entries plus dΣ iΔh_i. Its absolute value is strictly below B by the chosen bound. Reducing modulo B first gives c=0. After division each successive power forces Δl_i−Δh_i=0 because these coefficients have magnitude at most six. The final coefficient gives ΣΔh_i=0. Thus all uncancelled new contributions come in full low/high pairs, equally many on the two sides.

If a pair changes, only one full pair per side can remain because there are only three slots. Their indices differ, so their sums differ by at least d. After canceling matching new singletons, the possible difference from the remaining old site on each side has absolute value at most max F<d. This contradicts c=0. If no pair changes, cancel all common new sites and obtain equal short old sums. Padding with repetitions of any old site reduces this to the B₃ property of F. The trivial case of an empty prescribed prefix can start with {0}.

## Iteration and sparsity

After fixing F and d choose k larger than the preceding stage with g(2k)≥d. Now choose B as large as necessary. This order of choices proves the stated upper rate. Every finite triple of sites occurs at a finite stage, so the union is an infinite ordinary B₃ set. As B→∞ with F,d,k fixed, every nonzero difference involving a new site tends to infinity: distinct new sites have leading powers of B separated, including the high-site differences B^j−B^i+d(i−j). Given a divergent envelope ψ and an old finite stage, choose a cutoff C above the previous maximum difference with ψ(C)≥(|F|+2k)², then choose B so every new site and every new positive difference exceeds C. Future stages impose the same condition with increasing cutoffs. This keeps both cumulative counts eventually bounded by ψ. In particular the superlinear lower bound can be nearly saturated in an extremely sparse single row, while a positive original liminf enforces the larger N^(3/2) lower rate.

For individual finite rows without a fixed infinite ambient row, the universal minimum at even size 2k is just k−1. Indeed k distinct opposite-pair sums need at least that diameter, and the construction from F={0} has d=1. Each one of these finite examples extends to an infinite row by freely adding increasingly separated sites. An infinite selection of such minimum-width examples inside the same infinite row is excluded by the earlier uniform superlinearity.

The BigInt verifier checkers/verify_slow_palette_width.mjs checks four nested stages after the fixed five-site seed {0,1,4,26,38}. The last stage has 47 sites, 18,424 different unordered triple sums, and 1,081 different positive gaps. It tests the claimed ordering, exactly spaced opposite-pair sums, all pair-sum translates, and the absence of unintended differences below the prescribed cutoff. The closed formulas prove the arbitrary-iteration statement; the examples test the arithmetic independently.
