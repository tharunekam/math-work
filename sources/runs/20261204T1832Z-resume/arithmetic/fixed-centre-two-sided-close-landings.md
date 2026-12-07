# Two-sided close prime landings at a fixed totient-ratio centre

Paper argument, 4 December 2026. A finite positive derivative would require a positive amount of weight from quarter-power prime landings on both sides of the same centre in every power annulus. The conclusion strengthens necessary conditions. The two requirements are compatible with one another.

## Statements

Fix an interior real x. For squarefree n with d=φ(n)−xn>0 put A=φ(n)/d, W=1/[d log²(2A)], and call n eligible when P⁺(n)<A, with P⁺(1)=1. For q>P⁺(n) prime, a positive landing is an immediate eligible-to-eligible edge n→nq. A negative landing is a first strict crossing r_m<x≤r_n with m=nq and r_m=φ(m)/m. For such a negative landing set A_m⁻=φ(m)/(xm−φ(m)) and W_m⁻=1/[(xm−φ(m))log²(2A_m⁻)]; only A_m⁻≥2 is needed. For a positive landing write A_m⁺=A_m and W_m⁺=W_m.

Fix C>1 and 0<η<1. Let H_±(T;η,C) be the sum of W_m^± over landings from positive eligible parents n with

    0 < ±(q−A_n) < A_n^η,               T < A_m^± ≤ T^C.

For the positive sign assume a finite positive right derivative r at x. For the negative sign assume also a finite left derivative l; this excludes attained interior centres by the first-crossing criterion. Write c_r=e^γ x r, c_l=e^γ x l and θ=17/30.

For θ≤η<1 the limits are

    H_+(T;η,C) → c_r log C /(2−η),
    H_−(T;η,C) → [c_l − c_r(1−1/(2−η))] log C.                        (1)

For 0<η<θ put

    D(η) = 1−1/(2−θ) + ∫_η^θ 2 dt/[t(2−t)²].

Then

    liminf H_+(T;η,C) ≥ c_r[1−D(η)] log C,
    liminf H_−(T;η,C) ≥ [c_l−c_r D(η)] log C.                        (2)

In particular a two-sided finite derivative d>0 forces each of H_+ and H_− at η=1/4 to have lower limit at least

    [4/7 − (1/2)log(119/43)] e^γ x d log C.                           (3)

The bracket is approximately 0.06247 and is strictly positive, as exp(8/7)>119/43 already follows from the first four terms of its Taylor series. If moreover 1<C<7/4, each sign has a number of distinct landing nodes divided by log T tending to infinity. The union of the two signs in that annulus is an antichain in the increasing-prime tree: none is an ancestor of another. This cardinality condition uses the finite two-sided derivative, whereas the positive weighted assertion in (1)–(2) uses only the finite positive right derivative.

## Eligible parent measure and removal of ordering restrictions

For each fixed b>1 the right-prefix tangent gives

    ∑_{eligible n: Y<A_n≤bY} W_n = [c_r log b+o(1)]/log Y.            (4)

Here is a direct proof accounting for the boundary P⁺(n)≈A_n. First take all patterns whose primes are ≤bY. For y=Y(r_n−x), the shell in (4) has endpoints tending to x/b and x. The right-prefix tangent says Y times the probability measure of y for this cutoff tends on every positive compact interval to r dy. This is (4) of the worker's right-fibre note after replacing its cutoff by bY and rescaling the test. On this shell A_n/Y=1/Y+x/y exactly and log(2A_n)/log Y→1 uniformly. The endpoints of the limiting interval have zero mass. Each pattern has prefix probability M(bY)/φ(n), and W_n=A_n/[φ(n)log²(2A_n)]. M(bY)log Y→e^(−γ). The resulting main term in (4) is obtained by integrating x/y over [x/b,x].

In fact the parents in this shell with P⁺(n)≥A_n/2 and P⁺(n)≤bY have total W=O_b(1/log² Y). Delete their largest prime s. It lies in [Y/2,bY]; deleting it enlarges r_n by O_b(1/Y) and leaves its displacement from x in a positive compact interval on the y-scale. At the common cutoff bY the sum of 1/φ(n/s) over that enlarged band is O_b(log Y/Y) by the same tangent. The deleted odds sum ∑_{Y/2≤s≤bY}1/(s−1) is O_b(1/log Y) by the prime-counting upper bound. Multiplying by the uniform upper bound O_b(Y/log²Y) for A_n/log²(2A_n) proves the claim. Removing the ineligible nodes therefore preserves (4). Summing the stronger error over dyadic Y shows that the eligible parents with P⁺(n)≥A_n/2 have finite total W. The finitely many eligible nodes with bounded A create no issue.

For any fixed 0<α<β, (4) on dyadic shells and the endpoint-shell bound yield

    ∑_{eligible n: T^α<A_n≤T^β} W_n → c_r log(β/α).                    (5)

Each o(1) in (4) is uniform once Y exceeds a fixed threshold. Summing the errors across the power annulus costs o(1), since the sum of the reciprocals of the dyadic logarithms there is bounded. The same calculation gives ∑_{eligible,A≤T}W_n∼c_r log log T. These estimates are not obtained by dropping the lower prime cutoff from the Tonelli identity.

## Total landing mass on each side

Every positive eligible node other than the initial one has a unique preceding eligible ancestor in the increasing-prime tree. By the reviewed all-real first-return bound, the total landing weight from paths with an ineligible intermediate node, starting from a given large-A eligible parent, is O(W log log(3A)/log A). In fact all such landings together have finite weight under the present tangent: (4) bounds their sum on parent dyadic shell A≈2^k by O(log(2k)/k²). The finitely many small-A parents have finite first-return weight, as proved in the first-return note. Their contributions and the total excursion contribution thus have vanishing tails in the landing parameter. By (5), the total of the immediate positive landings in T<A_m≤T^C tends to c_r log C.

On the negative side, put s=x−r_m, y=x/s=1+A_m⁻ and give each genuine crossing its original weight 1/φ(m). The left first-crossing criterion says that its tail for y>t is S_x(x/t)=(c_l+o(1))log(t)/t. This includes c_l=0 using additive o(1). Weighting this measure by g(y)=(y−1)/log²(2(y−1)) yields exactly W_m⁻. Partial summation over 1+T<y≤1+T^C gives limiting total c_l log C: endpoint terms are O(1/log T), g′(y)∼1/log² y, and the integral of dy/(y log y) over this power interval tends to log C. This partial summation uses the exact strict tail and so also covers endpoint atoms. If the finite left derivative exists, x is not attained, since an attained x has S_x(h)=∞ for every h>0. Thus every crossing has a positive parent, and q<A_n together with q>P⁺(n) forces that parent to be eligible.

## Rows of prime insertions

For u=|q−A| and q=A±u the exact landing equations on the corresponding side are

    |φ(nq)−xnq|=du,     A_m^±=A(q−1)/u,
    W_m^±/W_n=f_±(u)=[log(2A)/log(2A(A±u−1)/u)]²/u.                 (6)

For incoming positive ordinary rows the range q is bounded by A+√(A²−A). For all sufficiently large A, all A<q≤3A/2 are eligible; the remaining eligible q have A/2<u<A, and (6) plus π(2A)≪A/log A bounds their total row ratio by O(1/log A). On the negative side, q≤A/2 gives q−1≤A_m⁻≤2(q−1). For A_m⁻≥2 its row ratio has sum

    ≪ (log² A/A) ∑_{q≤A/2} 1/log²(2q) ≪ 1/log A.

The last bound follows by splitting at √A. Both tails have finite aggregate landing weight by (4). Small-A parents have only finitely many immediate edges on either side. For either sign we may therefore evaluate the far rows on A^η≤u≤A/2. Here, when P⁺(n)<A/2, all such primes are allowed. Parents with P⁺(n)≥A/2 have finite aggregate W as proved above. For a fixed η>0 their far row ratios are uniformly bounded by the estimates below. These parents may consequently be discarded when evaluating the far contributions on either side. No such deletion is made for their possibly large close weights.

If t=(log u)/(log A) then the landing logarithm on these rows satisfies

    log A_m^± = (2−t)log A+O(1),                                      (7)

uniformly. For every fixed α,β with θ<α<β≤1, the far row ratio summed over α≤t<β and u≤A/2 tends, uniformly as A grows, to

    ∫_α^β dt/(2−t)².                                                   (8)

For 0<α<β≤1 the upper bound for its limsup is

    ∫_α^β 2 dt/[t(2−t)²].                                             (9)

Here and below an exponent endpoint can be assigned to either adjacent bin. A single possible endpoint prime has row ratio O_α(A^(−α)).

To verify (8), write N_±(z) for the count of primes between A and A±z, with the positive count convention on either side. The short-interval prime number theorem gives N_±(z)=(1+o(1))z/log A uniformly for A^α≤z≤A/2 when α>θ. For its stated upper range x^0.99 one can tile longer intervals by intervals of a fixed power A^v with θ<v<min(α,0.99). The last remainder is negligible uniformly, even by the trivial bound O(A^v), because z≥A^α. For the negative sign all left endpoints stay comparable to A. Partial summation against the decreasing f_± gives (8). More explicitly, if U denotes the logarithm in the denominator of (6), then −u U′=(A−1)/(A±u−1)=O(1), with a positive sign on both sides. Hence −f_±′=(1+O(1/log A))f_±/u on these intervals, and U=(2−t)log A+O(1). The endpoint terms N_±(z)f_±(z) are O_α(1/log A). Substituting z=A^t in the derivative integral gives (8). For (9), use the interval Brun–Titchmarsh bound N_±(z)≤(2+o(1))z/log z, uniformly over z≥A^α, in the same calculation; drop the negative lower endpoint for an upper bound. For β=1 the upper cutoff A/2 changes the t endpoint by O(1/log A). Sending α down to θ using (9) on the shrinking extra interval gives the same asymptotic for rows starting at θ. This does not require a short-interval theorem exactly at its threshold.

## Transfer from parent scale to landing scale

To count landings with T<A_m^±≤T^C, partition the interval of offset exponents into fixed bins [α,β]. By (7), if such a landing exists then its parent lies, up to vanishing endpoint-exponent errors, in

    T^(1/(2−α)) < A ≤ T^(C/(2−β)).

Conversely, every edge in this bin from a parent in the smaller interval

    T^(1/(2−β)) < A ≤ T^(C/(2−α))

has its landing in the desired annulus, after slightly moving the endpoints inward. Take the mesh sufficiently fine that the latter interval is nonempty. Formally one may first enlarge or shrink the four displayed exponents by a fixed ε>0 to absorb the O(1) in (7), apply (5) and then let ε decrease to zero. The limits of the outer and inner parent masses in (5) are respectively

    c_r [log C + log((2−α)/(2−β))],
    c_r [log C − log((2−α)/(2−β))].

Multiply these bounds by the appropriate row limit in (8), or for an upper bound by (9). The log correction is uniformly O(mesh), while the sum of all the row integrals on [η,1] is bounded for each fixed η>0. Letting the mesh decrease to zero proves that for η≥θ the far landing weight inside the annulus tends to

    c_r log C ∫_η^1 dt/(2−t)² = c_r(1−1/(2−η)) log C

for each sign. For η<θ its limsup is at most c_r D(η) log C, by combining (8) above θ with (9) below it. To include the threshold in either estimate one may squeeze a bin [θ,θ+ε] using (9) before ε↓0. The globally finite error families identified earlier have vanishing tails in the landing annulus. Subtracting these far estimates from the separately proved total positive and negative masses proves (1) and (2). Evaluation of the integral at 1/4 gives (3).

## Number and incompatibility of close landings

At a finite two-sided derivative the moving-cylinder obstruction gives |φ(m)−xm| log m→∞ over all squarefree m→∞. Consequently W_m^± log A_m^±→0 uniformly as eligible/crossing A_m^±→∞. Indeed if |φ(m)−xm|≥1 then the assertion is immediate; otherwise m=(A_m^± |φ(m)−xm|)/r_m=O_x(A_m^±) since r_m→x. In the second case the moving-cylinder divergence gives |φ(m)−xm| log A_m^±→∞. The finite set of bounded denominators causes no exception when A_m^±→∞. Thus each landing counted in (3) is o(1/log T) uniformly, and the lower bound in (3) yields the stated cardinality conclusion on each side.

Any close jump with exponent η satisfies A_m^± ≫ A_n^(2−η) at a large parent, by (6). Along a positive path A strictly increases; a negative first crossing cannot be an ancestor of a later positive node or another first crossing. If one of two close landings in the annulus is an ancestor of the other, the earlier one must therefore be positive and the later landing has A_m^± ≫ T^(2−η). For 1<C<2−η this contradicts its membership in the annulus when T is large. This proves the joint antichain claim.

The positive lower bounds concern two sets of children. They impose no requirement that the same parent supply a close landing on both sides. The prime count and spacing near A depend on the weighted arithmetic distribution of these parents. The almost-all version of the short-interval prime number theorem bounds exceptional starting positions in unweighted counting measure. The right-prefix tangent used in (4) estimates fixed rescaled intervals and supplies no comparable bound on that exceptional set. The argument therefore does not exclude the simultaneous positive and negative landing weights in (3), nor does it construct a point realizing them.

**Dependencies and sources.** The all-real first-return estimate and the strict right-fibre criterion are the w28 paper notes in Git blobs 801079ec0ead7050bcc019bab60976647564732b, 07ffea858785914e196288230e45479da6643dd5 and 177efee12f60db2908df6577cf53f55c2f48fc24 in tharunekam/math-work. The left criterion and moving-cylinder condition are in the same worker's [first-crossing note](https://github.com/tharunekam/math-work/blob/a1c16307c79e392853df203c6720cd88cac0fe3a/research/math-fleet/workers/w28/runs/20261204T0657Z-erdos50/negative/first-crossing-mass.md) and [moving-cylinder note](https://github.com/tharunekam/math-work/blob/a1c16307c79e392853df203c6720cd88cac0fe3a/research/math-fleet/workers/w28/runs/20261204T0657Z-erdos50/negative/moving-cylinder-obstruction.md). The uniform prime input is [Guth and Maynard, Corollary 1.3](https://arxiv.org/html/2405.20552v2#S1), with the distinction about exceptional sets in their Corollary 1.4. For the upper sieve use [Montgomery and Vaughan](https://doi.org/10.1112/S0025579300004708), also quoted explicitly at the start of [Ford](https://www.ford126.web.illinois.edu/wwwpapers/sigphi.pdf). This is a paper deduction without formal verification or a literature-priority claim.
