# A common-anchor argument for all layers in sufficiently large dimensions

This asymptotic mathematical result leaves finite dimensions unresolved. It uses the scalar proof in ../combinatorial/scalar-base-proof.md, the deterministic translation in common-shift-donor.md, and a constant-probability upper-occupancy event specified below. The latter also has a short asymptotic proof at the end. No finite-dimension cutoff or exhaustive verification below such a cutoff is claimed.

Write m=n−1, r=2m and D=nr. Use z as the minimum coordinate, u_1,…,u_m for the ordered upper offsets, d for the z-degree and s=D−d. A normalized symmetric monomial mean on upper exponents α is written S_α. Class t,h of the RHS has minimum exponent a=2h+tr, h lower upper-exponents w=2h−2t and m−h high upper-exponents w+2n, with mass c_{t,h}=2^(−n)binom(m,h). Each LHS orbit has minimum exponent b=nK_0 and remaining upper exponent partition λ equal to n times the sorted positive or zero upper occupancy counts. The complete multinomial K has r trials spread uniformly among n labels.

## Normalized common-anchor comparison

A class with minimum exponent b and upper partition λ has layer polynomial [z^(d−b)]S_λ(u+z), of mass binom(D−b,s) at u_i=1. It is zero if d<b. Given a donor and target with minimum exponents b and a, set j=max(a,b). Suppose that **each** upper exponent produced by deleting j−b units from the donor λ majorizes **each** upper exponent produced by deleting j−a units from the target β. At this anchor, the two upper polynomials divided by their respective masses at 1 are mixtures of normalized monomial means. Coefficientwise ordered Muirhead gives dominance of the normalized donor over the normalized target. Then shift all u_i by an additional common v and extract [v^(d−j)]. Translation acts on the first upper gap only and preserves ordered coefficientwise positivity. By the binomial composition identity, the result is

    [z^(d−b)]S_λ(u+z)/binom(D−b,s) ≥ [z^(d−a)]S_β(u+z)/binom(D−a,s).

Both sides have equal mass 1 at u_i=1; this comparison holds whenever d≥j.

## A typical donor dominates every central target

Call h central when .48n≤h≤.52n. On the m upper donor coordinates write Z,O,T for the numbers with occupancy 0,1,2. Call the donor good when

    Z≥.12n,   Z+O≤.46n,   Z+O+T≥.55n,   2Z+O≥.52n,   K_0≤n/200.

The good event has probability at least 1−C exp(−c n) for some positive absolute constants and all sufficiently large n. Indeed the expected proportions Z/n, O/n, T/n converge to e^(−2), 2e^(−2), 2e^(−2), from the elementary one-label binomial formula. The limiting bounds are strict (.1353>.12, .4061<.46, .6767>.55, .5413>.52). All four count statistics change by a bounded constant if one labeled draw is replaced, so the bounded-differences inequality gives an exponentially small failure probability. The same inequality applied to K_0, whose mean is less than 2, bounds its failure probability exponentially. The event is invariant under permuting the upper labels.

For any good donor and central h, the bottom h upper counts have sum 2h−2Z−O. If B_h is the bottom-h sum of λ itself, then

    hw−B_h ≥ 2h²−2h−n(2h−.52n) ≥ .02n²−2n,

since the quadratic 2h²−2nh is minimized at h=n/2. For large n this exceeds n²/200. If b≤a, deleting a−b donor units can only decrease its bottom-h sum. Since β has just two levels, checking that single interior breakpoint proves the needed majorization at the anchor.

If b>a, let Δ=b−a≤n²/200. The target deletion partition MOST concentrated in majorization order is obtained by deleting all Δ from the smallest upper entries first: its first j prefix sum equals min(the original top-j sum, the remaining total) for every j. Because w≥.96n−2 and h≥.48n, Δ<hw. The extremal result therefore preserves all m−h high entries, leaves some w entries unchanged, has at most one partially reduced low entry, and has at most ceil(Δ/w)≤.01n depleted low entries. A partition majorizes this extremal partition once its sums at the target's interior corners meet the latter's sums, by concavity of sorted prefix sums. At the top m−h corner the requirement on the donor is B_h≤hw−Δ, already proved. The one or two remaining corners are checked from the bottom, since the donor has at least .12n zero entries and the affected low entries number at most .01n. Hence the common-anchor comparison holds. This proof handles every resulting deletion, not just its mean.

For d≥D−16n and sufficiently large n, every good donor has b≤n²/200<d and every RHS class has a≤4n<d. Thus normalized good-donor layer polynomials each dominate each normalized central-target layer polynomial throughout this range.

## Uniformly small amounts cover all noncentral targets

Use the upper-only common donor event of common-shift-donor.md. Its mass M_n is bounded below by an absolute constant >1/20 in large dimensions, as proved below. A noncentral class can be paid for, at any d, using at most c_{t,h}/M_n times the full polynomial L[d]; this follows from the class-cost bound binom(d,a)/binom(D,a)≤1. The total mass of noncentral classes is exponentially small by the binomial concentration of h about (n−1)/2. Consequently there is a number ε_n≤C exp(−c n) such that ε_n L[d] dominates all noncentral RHS classes together for every d. The portion (1−ε_n)L[d] remains available.

## Scalar margin and combination

Let A_d=L[d](1,…,1) and B_d=R[d](1,…,1); both are bounded above by binom(D,s). For all 2≤s≤16n and large n, the existing one-outlier scalar convex-order theorem gives the quantitative margin

    (A_d−B_d)/binom(D,s) ≥ c_0 n^(−3)

with fixed c_0>0. To see this, decompose the convex sequence φ(k)=binom(D−k,s) into an affine term plus hinges (k−j)_+. Its hinge coefficient at 2n is binom(D−2n−1,s−2), while every other hinge also has a nonnegative expectation difference. The proved scalar call gap at 2n is at least c n for large n; see the exact formulas in the scalar proof. Finally

    binom(D−2n−1,s−2)/binom(D,s)
    = [s(s−1)/(D(D−1))] ∏_{i=0}^{s−3} [1−(2n−1)/(D−2−i)].

The empty product at s=2 is 1. For all other s≤16n and sufficiently large n, every factor is at least 1−2/n and there are at most 16n factors. The product has a fixed positive lower bound as n grows. This proves the claimed margin.

The layer mass lost to bad L donors is at most C exp(−cn)binom(D,s), since each orbit has mass at most its original probability times binom(D,s). Removing the ε_n allocation costs at most the same order. In particular the scalar mass of the remaining good donors is at least B_d, and hence at least the total mass of the central classes, for every 2≤s≤16n and sufficiently large n. Since **every** normalized good donor dominates **every** normalized central target, averaging proves coefficientwise dominance for the two families with these respective masses. Add the already-funded noncentral classes. This proves L[d]≥R[d] in the whole range. For s=0,1 the polynomial difference vanishes: its value and all first derivatives on the diagonal vanish by symmetry and homogeneity.

For s≥16n put x=d/D. The upper-only common donor gives the sufficient cost bound

    M_n^(−1) [(1+x²)/2]^m (1+x^r)/2 ≤ M_n^(−1) exp(−s/(4n)),

using 1−x²≥1−x=s/D and m=D/(2n). Since M_n>1/20 eventually, at s≥16n this is at most 20e^(−4)<1. Thus these layers also have coefficientwise dominance.

## The common upper-only donor event has constant mass

Condition all r trials to avoid the minimum label. The remaining m upper occupancy counts sum to r=2m. Let B_h be the sum of the lowest h counts and H_j=Σ_i(j−K_i)_+. The standard sorted-sum identity

    B_h = max_{j nonnegative integer}(hj−H_j)

follows by taking j at a sorted h-th count; every other j yields at most B_h. We need B_h≤2h(h−1)/n for h=1,…,m−1. For j≥8, H_j≥mj−r, and with q=m−h≥1 one has

    r−2h(h−1)/n = 4q+4−2(q+1)(q+2)/n ≤8q.

Thus only j=1,…,7 need any test. For j=1,2,3 the maximum of hj−2h(h−1)/n over real h is nj²/8+j/2+1/(2n). For j=4,…,7 the maximum over 1≤h≤m−1 occurs at h=n−2 and equals (j−2)n+10−2j−12/n.

For each fixed j, E H_j/n→E(j−N)_+ for N Poisson of mean 2, by the finite binomial probabilities at counts <j. For j=1,2,3 those limits are e^(−2), 4e^(−2), 9e^(−2), respectively. Each strictly exceeds j²/8 because exp(2)<8. For j≥4 the limiting value is j−2+E(N−j)_+, strictly greater than j−2. Each H_j changes by at most 2 if one of the r independent draws is replaced. Bounded differences and the fixed positive margins therefore imply that all required inequalities hold with conditional probability 1−C exp(−cn) for some positive constants. Unconditioning multiplies by (1−1/n)^r→exp(−2)>1/20. Hence M_n>1/20 for sufficiently large n, as used above.

Combining these arguments establishes the conjectured coefficient signs for all sufficiently large n, subject to independent review. It gives neither an effective small cutoff nor a method verifying the finite intermediate dimensions; those are still required for a full solution in every n≥3.

## An explicit sufficient asymptotic cutoff

The preceding estimates may all be made simultaneously valid for **n≥25,000,000**. The cutoff is conservative and does not settle the substantial remainder. Here are the details.

1. A single Poisson(p) variable has total variation distance at most 2p² from a Bernoulli(p) variable for 0≤p≤1. Couple first to the indicator of being nonzero (mismatch at most p²/2 by the second factorial moment) and then to Bernoulli(p) (mismatch p−(1−exp(−p))≤p²/2). The displayed looser 2p² bound follows. Independent couplings give a total variation bound by the sum of coordinate errors, also after summation. Thus a conditional single upper count Bin(2m,1/m) differs in total variation from Poisson(2) by at most 4/m, and an unconditional count Bin(2m,1/n) by at most 6/n (add an independent Poisson(2/n) to obtain mean 2). For any statistic valued in [0,L], its normalized upper-coordinate sum has expectation per n within 7L/n of the Poisson expectation, accounting for the m/n factor.

2. Use 16/121≤exp(−2)≤9/64, by 8/3≤exp(1)≤11/4. The four unconditional central count thresholds have expectation margins at least n/200 at the stated cutoff: the smallest limiting margin is bounded below by 64/121−.52>.008, exceeding .005 plus the negligible 14/n error. K_0 has mean <2 and the test at n/200 thus has margin n/400. Replacing one draw changes each count statistic by at most 2, and K_0 by at most 1. In the bounded-differences inequality Pr(f−Ef≤−t)≤exp(−2t²/Σc_i²), or its upper-tail version, r<2n. The total bad donor probability is at most 5 exp(−n/160000).

3. Conditional on excluding the minimum, the same argument shows that the expected H_j, for j=1,2,3, exceed nj²/8+j/2+1/(2n) by at least n/200. The smallest limiting margin is at j=1, namely exp(−2)−1/8≥16/121−1/8>.0072. Their combined failure probability is at most 3 exp(−n/160000). For j=4,…,7 the single event max K_i≥8 suffices, because H_j=jm−r+Σ(K_i−j)_+≥jm−r+8−j, exceeding the required threshold by 12/n. The expected count V of labels with at least 8 trials is at least m(Pr(Poisson(2)=8)−4/m) ≥ m/1300−4. Here Pr(Poisson(2)=8)=2^8 exp(−2)/8!>1/1300. Distinct indicators 1(K_i≥8) have nonpositive covariance: conditionally on K_i=u, the other count is Bin(r−u,1/(m−1)), whose upper tail decreases in u. Hence Var V≤EV and Pr(V=0)≤1/EV≤1/(m/1300−4). The conditional common-donor probability therefore exceeds 1/2 throughout the indicated range. The unconditional donor mass is at least (1/2)(1−1/n)^(2m)≥(1/2)(18/49)²>1/20, using the elementary bound in the scalar proof.

4. If h is noncentral it deviates from its Bin(m,1/2) mean by at least .01n. The bounded-differences inequality gives Pr(noncentral)≤2 exp(−n/5000). Thus ε_n≤40 exp(−n/5000). Together with the bad L mass, the error in scalar units binom(D,s) is at most 45 exp(−n/160000).

5. For n≥100 the proved call gap at 2n is at least n/50 from its lower bound 191n/4802−1/2−2^(1−n). In the window 2≤s≤16n the product for the scalar margin has all factors ≥1−2/n when n≥100; its value is at least exp(−64) by log(1−2/n)≥−(2/n)/(1−2/n)≥−4/n. Therefore the normalized scalar margin is at least exp(−64)/(100 n³). It exceeds the total error from step 4 whenever n/160000≥64+log(4500)+3log n. At n=25,000,000 the left side exceeds 156 and the right side is less than 127 (log 4500<9, log 25,000,000<18). The difference increases thereafter by differentiation. All inequalities in the geometric comparison hold already for n≥10000; in particular .02n²−2n>n²/200 and ceil((n²/200)/(.96n−2))<.01n. Also d≥D−16n exceeds n²/200 and 4n.

No search, finite coefficient table or floating-point comparison enters this stated cutoff.
