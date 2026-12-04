# A conditional all-height corridor from signed carry paths

**Status.** The transfer and scalar estimates below have exact integer verifiers. The corridor induction is a paper argument using the archive's rank-step, difference multiplicity and fractional-transfer lemmas. Its finite startup hypothesis has not been established. The registered coin conjecture remains open.

## Scalar signed-digit paths

For 0≤d<2^l, let b_i be its l low-to-high binary digits. A path consists of c_i in {0,1}, starting with c_0=0 and allowing either terminal carry. Each digit δ_i=b_i+c_i−2c_(i+1) must be −1, 0 or 1. Its two counts P,N count positive and negative internal digits. Price +1 at θ and −1 at 1−θ. Let m_θ(d,c) be the minimum price starting with carry c, without charging the terminal carry. Write m_θ(d)=m_θ(d,0). The dyadic integer identity adds the terminal term c_l 2^l.

For relative integer prices p,n=d₀−p, consider a high suffix with minima V_0,V_1 and Δ=V_1−V_0. Both terminal minima are zero. Incorporating a low bit b=0 yields minima (V_0, min(V_0+p,V_1+n)); for b=1 they are (min(V_0+p,V_1+n), V_1). Hence −n≤Δ≤p throughout. For b=0 the updated Δ is min(p,Δ+n) and V_0 is unchanged. For b=1, Δ becomes max(Δ−p,−n) and the increment of V_0 is g=min(p,Δ+n). The real-price derivation is identical, yielding |m_θ(d,0)−m_θ(d,1)|≤1 uniformly in length.

## A bounded splice cost

Let 0<d<2^l. The lower envelope m_θ(d) of the finitely many affine path prices is concave. Its values at θ=0,1 are zero: ordinary positive bits give the first, and d=2^l−(2^l−d) gives the negative internal path for the second. At θ=1/2 the price is positive. The maximum is attained in the interior. At such a maximizer θ*, there are optimal paths whose slopes P−N are respectively nonnegative and nonpositive, possibly the same zero-slope path. This follows by taking the left and right slopes of the piecewise-linear lower envelope.

At a cut j, take the low digits from one such path A, the high digits from the other path D. The resulting internal pair of counts need not describe a valid uncorrected path. Its price is at most m_(θ*)(d)+1: the optimum for the high suffix with incoming carry c_j^A has been replaced by the optimum with incoming carry c_j^D, and these two prices differ by at most one. Every suffix of an optimum minimizes for its incoming carry since the endpoint is free. As j ranges from 0 to l the imbalance runs between the two extremes with increments of absolute value at most two, since only one signed digit changes. For some j its absolute imbalance is at most one. Therefore the larger of its two counts is at most its weighted price plus one.

Correct this splice to an exact signed integer payment by adding
(c_j^A−c_j^D)2^j + c_l^D 2^l.
The identity follows from telescoping low and high segments. At most two additional terms are used, including j=l. Hence an exact signed expansion has each count at most max_θ m_θ(d)+4. Normalize signs by ordinary carrying. Split the normalized positive and negative integers into their parts below U=2^l and their high coefficients times U. Since their difference d lies in [0,U), the high coefficients differ by zero or one, and can be replaced by empty high parts or by a single positive U. This does not increase either term count. The resulting masks have positions at most l.

## Exact uniform pressure

At tilt 12 the bit-transition matrix for rational θ=p/d₀ has one transition of weight 1 for low bit zero, and one of weight 2^(12g/d₀) for low bit one, with the Δ transitions above. Summing words of length l is the corresponding matrix power applied to ones and read at state zero. The matrix includes every Δ between −n and p; unreachable states only strengthen its bounds.

Run `OPENBLAS_NUM_THREADS=1 python check_dual_pressure.py`. The checker verified fourteen rational intervals covering [0,1/2], the smallest of length 1/2048. For each interval midpoint θ₀ it constructs a positive integer vector v such that
2^(12·radius) M_(θ₀) v ≤ (237/20) v,   max v/min v ≤ 64.
Every comparison, its two irrational factors included, is verified with integer powers and clearing denominators. Floating point only proposes v and the rounded rational upper factors. The pressure for any θ in the interval follows because m_θ for one length-l word changes by at most l|θ−θ₀|. To cover the remaining half, complement both input bits and all carries. This negates the signed digits, flips the incoming carry, and exchanges θ with 1−θ. Switching the incoming carry changes cost by at most one. Thus, uniformly for 0≤θ≤1,
Σ_(0≤d<2^l) 2^(12m_θ(d)) ≤ 2^18 (237/20)^l.

Call d bad if it has no signed masks through position l using at most h−1 terms per sign. The splice shows max_θ m_θ(d)≥h−4 for bad d. The parameter grid {0,1/l,...,1} approximates the maximum to within one by the same Lipschitz inequality (l≥1). Markov's bound and the union bound imply
bad(l,h) ≤ 2^78 (l+1) (237/20)^l 2^(−12h).

## A uniform aligned-window bound from smaller corridors

Write α=h/s, H=H₂(α), λ=H+1/1000 and l=floor(λs). Assume h≥22,000, s≥3h+1, and α≥7/64; then s≥65,536. The archived slope-7/64 cone directly handles smaller α with room 3B/64. Suppose all strictly lower-height corridors are available at s'≥3h'+1, with base exceptions at height one or two (globally impossible) and any stronger independently known finite-height theorems. Room is charged below.

First take α≤1/6. The integer entropy checks in `check_induction_rates.py` show λ+2α<1. Any sign mask through l with at most h−1 terms satisfies the prefix dimension test. If a digit e has q digits at or above it then e≤l−q+1, so s−e≥2h+q−1≥3q+1. At actual centers C≥B adjoin mask digits in decreasing order. At the first failed augmentation the preceding rank equals q, its payment omits the added digit, and the power chain through 2^q times that digit exists. Rank-step gives a lower-height ray in the appropriate dimension. Thus all such masks are protected given the lower corridor room. In particular only bad differences d<2^l can occur between two actual centers in a common phase. An exact equality of the two signed-mask payments from distinct centers contradicts their simultaneous optimality; neither mask has a digit as large as B.

For 1/6≤α≤1/3 all differences below 2^l are forbidden, by deterministic coding. Split l into blocks of 512 starting from the high end with a short low block permitted. A full block uses at most 130 powers per sign by the cyclic construction in REPORT.md; r low positions need at most r/4+2. For an input block value v and incoming carry c use the masks for (v+c) mod 2^r. The one exceptional case v+c=2^r uses the empty mask and outgoing carry one. For the other cases ordinary carrying and cancelling any shared top bit leaves positive and negative masks below 2^r with an optional single positive terminal carry. These carries telescope between blocks. Including the final top carry, each side uses at most (130/512)l+3 terms. Since H(α)/α is decreasing and 6H(1/6)<3.901, λ≤3.907α. Hence this last count is at most h−1 when h≥22,000. For t=l−e=512k+r positions below the terminal bit, the top prefix including e contains at most 1+130k+min(130,r) digits. Here s−l>.08s≥264. Therefore s−e≥3q+1 for all descending prefixes, using 3min(130,r)−r≤260 and 512≥3·130. This proves lower-corridor protection in the deterministic regime as well.

For either regime the largest physical mask sum is <2^(l+1)Q. Center differences are tested in a normalized span <3·2^s: all real centers used at sites before 2A lie in [B,2A). Partition into bins of length 2^l in their shared phase, with at most T=4·2^(s−l) nonempty or possible bins. For occupancies t_i, the difference multiplicity bound gives Σ binom(t_i,2)≤2 bad(l,h). Since max(0,t_i−1)^2≤2 binom(t_i,2), the number of centers satisfies
C≤T+2 sqrt(T bad(l,h)).
In the deterministic regime the square-root term is absent. The number of aligned residuals per center is at most M≤(s+1)2^(Hs). Indeed ordinary smaller powers carry to distinct digits below 2^s, with at most h choices for the count of extra copies of 2^s, and Σ_(i≤h)binom(s,i)≤2^(Hs). Thus an aligned window has at most MC sites.

The term MT is at most 8(s+1)2^(.999s). For the square-root term put r₀=log₂(237/20). For 7/64≤α≤1/6 one has
1+12α−(1+r₀)H > .010.
To certify this, use the cross-entropy upper bound H≤log₂(50/43)+αlog₂(43/7). The checker verifies r₀<3.567, the two cross-entropy logarithms below .2176 and 2.619, and the required linear inequality at both endpoints. Consequently
1+12α−(1+r₀)H−(r₀−1)/1000 > .007.
Substitution in 2M sqrt(T bad) bounds it by 2^41 (s+1)^(3/2) 2^(.9965s). In these estimates l≤λs and l≥λs−1. For s≥65536, s+1≤2^(s/3600), as follows by checking s=65536 and comparing derivatives thereafter. Each of the two contributions is less than 2^(.9995s)/2. Hence W=ceil(2^(.9995s)) consecutive test sites cannot all have aligned optima.

## Travel and conditional induction

At a fractional site the archive's fractional-transfer argument produces a new ray with h'≤h, start increased by at most (W+2^h)Q, and s'−h'≥s−h+1. In particular s'≥3h'+1 and, at unchanged height, s'>s. At a protected-mask test a lower height starts no further than N+(W+2^(l+1))Q. Since λ<.92 throughout, these charges and the original one-high window fit inside 4·2^(−s/2000)B for s≥65536. This is in addition to the lower-rank room reserve. If a test site is fractional, no aligned-window counting assumption is used for it. If all are aligned, all bounding masks are tested at centers no larger than the final tested site.

Suppose the finite base heights h<22,000 each have a sufficient room rB for every s≥3h+1, with r≥3/64. Then define the additional reserve at height h as Σ_(s≥3h+1)4·2^(−s/2000). Before a strict height drop a given dimension s is visited at most once. A same-height sequence terminates because the positive dyadic step divides fixed B and the dimension strictly rises. At a lower-height drop or failed protected mask apply induction with the reserves for smaller heights, or stop directly at the known slope-7/64 cone. This proves all heights. The sum of the additional reserves over h≥22,000 is ≤32,000,000·2^(−33)<.004. Indeed sum the s terms in blocks of 2000 for a bound 4000·2^(−3h/2000) before the factor four, and sum h in blocks of 1000 for a further factor at most 2000. Thus r≤.996 would keep the complete large-height corridor strictly below one unit B.

The uncomputed base runs from the current finite frontier through h=21,999. The constants above deliberately permit direct verification. The first-offset-to-ray theorem also requires checking actual prefix dimensions and room for its selected signed witnesses. This conditional result supplies neither that bridge nor the missing finite base. The determinant/Sidon bounds concern actual centers before 2A; they do not impose an unproved periodicity assumption on the coin system.
