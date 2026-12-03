# MO 121687 — mathematical proof map and formal obligations

The conclusion concerns all n≥3 and every coefficient, including mixed monomials involving arbitrarily many cumulative increments. This map assembles the direct small cases, genuine rational transport certificates, and top-group inequalities into one computer-assisted mathematical proof. It is separate from a Lean proof or an official checker verdict.

## Exact statement and reduction

Put `r=2n−2`, `x_i=y_1+...+y_i`, and let `P=Πx_i`, `a_i=x_i^n`, `M=(Σa_i)/n`. For a polynomial in inputs a_i, ordered coefficient nonnegativity means coefficient nonnegativity upon setting these inputs to arbitrary cumulative sums of independent increments. Composing with any concrete ordered chain whose differences have nonnegative coefficients preserves that property. In particular, `a_i=x_i^n` qualifies because `x_j^n−x_i^n=(x_j−x_i)Σ_{k=0}^{n−1}x_j^(n−1−k)x_i^k` for j≥i.

Expand the original product by its set S of pure-power choices. If s=|S|<n, the unscaled term is

    P^(r−2s) Π_{i∈S} a_i².

The full-set term equals the empty-set term. Write `r−2s=qn+b` with `0≤b<n`. The balanced monomial `P^b` is at most, in ordered coefficients, the normalized b-subset mean of `Π_{i∈R} a_i`. Indeed `(n,...,n,0,...,0)` with b positive entries majorizes `(b,...,b)`. A unit balancing of any exponents U≥V+2 produces, after pairing the two assignments of the corresponding variables x,y, the identity

    x^U y^V + y^U x^V − x^(U−1) y^(V+1) − y^(U−1) x^(V+1)
       = (xy)^V (x−y)² Σ_{k=0}^{U−V−2} x^k y^(U−V−2−k).

Every permutation term is nonnegative after sorting the variables by increments. Repeating transfers until all powers are b proves the stated balanced-monomial inequality (and the same argument works for general donor-to-target majorization). Multiplication by the remaining nonnegative factors proves that it suffices to bound the rounded RHS, called H2 in the existing reduction PR #110491. It is exactly the expectation of `Π a_i^{C_i}`: choose a fair random subset S (fold the full subset into the empty subset), choose a conditionally independent uniform b-subset R, and take `C_i=q+2·1_S(i)+1_R(i)`.

The H2 left side is `M^r`, the generating polynomial of r iid uniform labels. All comparisons below are in ordered coefficients, with normalized probability weights.

## Exhaustive and certified finite dimensions

| Dimensions | Mathematical certificate |
|---|---|
| n=3 | Directly enumerate the 91 weak compositions of degree 12 and evaluate the original difference by integer multinomial/binomial sums. Passes with 3 zeros. H2 itself is false here, so this case is treated directly. |
| n=4,5,6 | Enumerate all H2 coefficients of degree r using its exact shape law, respectively 84,495,3003 coefficients. All are nonnegative; rounding then gives the original result. Standard-library code and results for these four cases are `verify_low_dimensions.py` and `low-dimensions-receipt.json`. |
| n=7,...,39 | A single paired redistribution of matched (1,3) counts adds a nonnegative monomial times a squared difference in expectation. A subsequent integer flow couples multinomial donor shapes to the redistributed RHS shapes in majorization order. Every directed edge weight and every vertex balance are checked exactly. See `../parametric-certificate/finite-17-39.md`, the two receipts `finite-7-16.jsonl` and `finite-17-39.jsonl`, and the stored positive grid edges for all 33 dimensions. The two ranges have respectively 2,517 and 71,778 positive edges. |

For the direct enumeration, a fixed original exponent vector α of total D contributes to the coefficient of y^m the exact integer `Π_{j=2}^n binom(Σ_{i≥j}α_i−Σ_{i>j}m_i,m_j)`. This counts allocations of the largest-index letters first. A negative or infeasible upper binomial argument contributes zero. The iid H2 coefficients instead have the immediate multinomial formula for the power of the mean linear form.

## All n≥40

Condition on s. In this range the fixed-s component is proved separately for **every** s; no signed cancellation between different s is required. The folded full set is included in s=0.

| Case | Certificate |
|---|---|
| q=1, all parameters | The full proof is in `TOP_Q1.md`. One baseline copy per color allows a shifted binomial avoidance bound for any internal doubled subset. A singleton layer preserves it coefficientwise. The 21,359 finite scalar arithmetic tests are in `top_q1.py` and `top-q1-receipt.json`. |
| q=0 and `34(s−1)≥31(n−1)` | `TOP_DENSE_DOUBLE.md` and the sharp-cutoff paragraph of `TOP_Q0.md` bound the doubled subset alone by the iid mean power, via a one-dimensional hypergeometric tilt. The independent singleton subset has its own without-replacement bound. |
| q=0, remaining s, top group g≥40 | `TOP_Q0.md` proves the two local put measures are nonnegative on every upper set. It uses 1D Jensen/tail comparison for the first put and a tangent to an explicitly convex binomial call sequence for the second. |
| q=0, remaining s, `2≤g≤39`, `n≥229` | `top_boxes.py` checks one full-support integer product reference law per g. Its increasing likelihood-ratio comparison applies to all such n,s at once. Every required upper-set mass is tested by a 2D dynamic program. `top-boxes-n229.jsonl` records all 38 certificates. |
| q=0, remaining s, `2≤g≤39`, `40≤n≤228` | `../root/finite_top/check.py` tests upper-set masses on 6,961 fixed-k dimension intervals covering all 402,230 triples. Here k=n−s, b=2k−2. Interval endpoints supply exact product reference marginals. The two receipts and two JSONL certificate files are under `../root/finite_top/`. |

In the top-group cases, suppose the predecessor is a and the g−1 largest current inputs equal a+z. The averaging operation replaces all g by `a+(1−1/g)z` and leaves the overall arithmetic mean unchanged. For q=0, let U,V count the two subsets within this group. They are independent hypergeometric variables. Conditional on u,v the group has L=2u+v slots, with predecessor count `C=2Ber(u/g)+Ber(v/g)` using independent Bernoullis. Its degree-d gain in the RHS after averaging equals the exterior multiplier times

    binom(L,d)(1−1/g)^d − E binom(L−C,d).

The exterior multiplier has nonnegative, coordinatewise nondecreasing coefficients in u,v because deleting a lower selected label replaces a lower input square or a lower input by the corresponding power of a. If L<d set that multiplier to zero. Thus nonnegative signed mass for every upper set proves the desired gain for all lower monomials. The q=1 version has an extra baseline and its local gain is nonnegative without transport. Start with a single largest variable and merge down one predecessor at a time; the new top gap is always a nonnegative linear combination of the old gaps. The endpoint RHS is exactly the original arithmetic mean to power r. Summing the gains and averaging fixed-s components therefore proves the full H2 inequality. Rounding gives the original polynomial.

## Finite interval audit

In the `40≤n≤228` computation the q=0 middle conditions are exactly `1≤k≤114` and

    max(40,2k−1) ≤ n ≤ min(228, floor((34k+2)/3)).

At fixed g,k the adjacent U odds are proportional to `(n−k−u)/(k−g+u+1)`, increasing with n, and the adjacent V odds are proportional to `(b−v)/(n−b−g+v+1)`, decreasing with n. Using the n_lo U law and n_hi V law therefore gives an increasing likelihood ratio to each actual product law. U's lower support `max(0,g−k)` is fixed; if n is varied in a box, n_lo−k≥g ensures its upper support is already full. V's upper support is `min(g,b)` throughout, and its lower endpoint can only increase when moving from n_hi to an earlier actual n. Singleton-n boxes need no comparison. The tested signed masses are the exact two-hinge ones when they both pass, otherwise the exact direct gains for every d with possible support.

`check_finite_coverage.py` independently expands both interval files, compares the resulting triples to the defining predicates themselves, and checks neighboring actual/reference likelihood ratios by integer cross-multiplication for every marginal in every covered triple. It reads the subset and arithmetic formulas in a representation different from the generator. Its receipt is `finite-coverage-review.json`.

## What remains for Lean and official acceptance

The mathematical proof above uses finite calculations with exact integers and rationals. The Python programs, stored integer flows, and independent audit receipts are not Lean theorems. A complete official formal proof still needs the following connected components.

1. Instantiate the original rounded H2 reduction from upstream or reproduce the integer balancing identity, coefficient order under multiplication and monotone substitution, and the exact target declaration.
2. Formalize the fixed-subset distributions by finite sums; the scalar hypergeometric formulas and probability language can all be eliminated in favor of finite binomial identities. Prove the top-merger identity and coupling-by-deletion monotonicity and establish upward-set test equivalence.
3. Verify the all-parameter q=1, dense q=0, and large-g analytic inequalities with the correct natural-number boundary cases. The use of elementary real logarithms and rational exponential estimates may be replaced with verified real-analysis lemmas.
4. Formalize the signed grid DP and the likelihood-ratio transport lemma, including truncated supports at endpoints. Reflect the 38 generic reference grids and 6,961 finite interval certificates into checked arithmetic. Hashing or calling an untrusted external Boolean alone is insufficient.
5. Formally check the low-dimensional combinatorial enumerations, the paired-redistribution identity, three-coordinate majorization reduction, coarsened grid, and the exact flow witness balances for n=7,...,39. A verified certificate verifier can avoid importing the external flow search.
6. Assemble the cases into the registered all-n theorem and pass the exact official checker. Until a successful receipt exists, the formal status is open.
