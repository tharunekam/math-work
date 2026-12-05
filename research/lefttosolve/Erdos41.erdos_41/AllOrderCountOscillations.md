# A rise before, and a fall after, every critical sum-count scale

Let A be any finite or infinite B₃ subset of the nonnegative integers, with repeated summands allowed. For an integer h≥1 write N_h(x) for the number of ordered h-tuples from A with sum at most x, and define W_h(x)=N_h(x)/x^(h/3) for x>0. For h=1,2,3 the same conclusions below hold with N_h replaced by the number of distinct h-fold sums at most x.

## A local theorem uniform over all B₃ sets

For each h≥1, λ>1 and δ>0 there are C>1, ε>0 and X₀ depending only on these parameters, with the following property. If X≥X₀ and W_h(X)≥δ, there exist

* X/C≤u<v≤X with v/u≤λ and W_h(v)−W_h(u)≥ε;
* X≤y<z≤CX with z/y≤λ and W_h(y)−W_h(z)≥ε.

In particular a definite rise must precede every sufficiently large individual high scale and a definite fall must follow it. The variation is visible at the prescribed local ratio λ, even if unbounded intervals lie between successive high scales. This conclusion needs no global lower-density hypothesis or stationarity.

If a_i≤Di³ for all ranks, every large scale is high for a suitable δ depending on D,h: all tuples whose entries are ≤X/h are admissible. Thus definite rises and falls occur with bounded multiplicative gaps for every fixed λ. They also occur at positive lower logarithmic Banach frequency if one samples the starting scale of a slightly wider local shell. To see that last assertion, apply the theorem at ratio √λ and vary the starting scale between v/λ and u for each witnessing rise or fall (with the analogous notation for either orientation). This interval has logarithmic length at least (log λ)/2. Any sufficiently long log window contains linearly many disjoint bounded-width macro windows in which to find such visits.

For h=3 the distinct-sum version says, unconditionally, that if the ordinary natural density of 3A exists then it is zero. Indeed a positive limiting density would supply arbitrarily large high scales with all nearby normalized counts converging to that same positive constant. Similarly the count of actual pair sums cannot be asymptotic to a positive constant times x^(2/3), and the vertex count cannot be asymptotic to a positive constant times x^(1/3).

## Compactness and the forbidden homogeneous endpoint

For T→∞ allow A to change with T and set μ_T=T^(−1/3) Σ_(a∈A) δ_(a/T). A finite vertex interval of length L has at most m vertices with binomial(m+2,3)≤3L+2. Indeed its triple sums are distinct integers in an interval of length 3L. Consequently scaled measures are vaguely precompact on [0,∞), and all limits have a uniform translated bound μ([a,b])≤C₀(b−a)^(1/3). In particular these limits have no atoms. The signed-label injection gives

    μ^⊗3{x+y−z∈J} ≤ 2|J|                                             (1)

for every bounded open interval J. At the discrete level, every uncancelled signed label with its positive summands ordered occurs at most once. On fixed scaled compact windows the cancelled diagonals contribute O(T^(−1/3)). Truncate the three variables, use product vague convergence and the open-set bound, and then expand the windows. These arguments work for varying finite rows too. A detailed version is in [StationaryTangents.md](StationaryTangents.md), and the integer injection itself is formalized in [PairWindowBudget.lean](finite-packing/PairWindowBudget.lean).

The class of measures with this uniform interval bound and (1) is closed under normalized dilation μ↦μ_R, where μ_R(E)=R^(−1/3)μ(RE), and under vague limits. For any fixed h the h-fold convolutions converge locally vaguely along a convergent sequence: on a bounded nonnegative sum interval all summands lie in a common bounded interval. Their cumulative functions converge at every x because the limiting convolution is atomless. This follows directly by testing upper and lower continuous cutoffs. It also gives uniform convergence on compact x intervals by monotonicity and a finite grid.

No measure σ in this signed-capacity class can satisfy

    σ^{*h}([0,x]) = L x^(h/3)  for every x>0, with L>0.              (2)

Take Laplace transforms at t>0, which are finite by the polynomial growth bound. The h-th power of the transform of σ must equal L Γ(1+h/3)t^(−h/3). The transform of σ is positive, hence a positive constant times t^(−1/3). Uniqueness of Laplace transforms gives σ(dx)=c x^(−2/3)dx with c>0. For an elementary justification of uniqueness here, weight the two locally finite measures by exp(−x), push them through x↦exp(−x), and apply polynomial density on [0,1] to the equal integer moments. This power-law measure violates (1) on (−1,1): in every large block take x,y∈[R,5R/4] and |z−x−y|<1/2. The product density is at least a constant times R^(−2), and the volume of the triples is a constant times R². These disjoint blocks, for R=4^j, give infinite mass.

## Proof of the uniform rise and fall

Consider a failure of the asserted future fall. For arbitrarily large integers j take a row and X_j≥j with W_h(X_j)≥δ such that no decrease of size 1/j occurs on any [y,z]⊂[X_j,e^j X_j] with z/y≤λ. This selection follows by negating the asserted uniform constants. Extract a subsequential scaled limit μ. Its continuous normalized profile w(x)=μ^{*h}([0,x])/x^(h/3) has w(1)≥δ. For 1≤y<z with z/y≤λ one has w(y)≤w(z) after taking the discrete limit, and concatenating such comparisons makes w nondecreasing on [1,∞). The upper interval bound gives w(x)≤C_h for all x. Thus w tends to a finite L≥δ at infinity.

Now take R→∞ within this limiting measure and extract a second vague limit σ of μ_R. For every x>0,

    μ_R^{*h}([0,x]) = x^(h/3) w(Rx) → L x^(h/3).

This is the forbidden case (2). The proof for the earlier rise uses a contrary sequence X_j≥e^(2j) and no positive increase on [X_j/e^j,X_j]. Its limit w is nonincreasing on (0,1] and tends to a finite L≥δ at zero. Scaling the limiting measure by R→0 yields (2) just as before. Taking the larger horizon and height threshold and the smaller amplitude gives simultaneous constants.

For h≤3, B₃ implies uniqueness of each unordered h-multiset sum (pad with any fixed vertex to three entries). For h≥2 the order-h ordered count differs from h! times the number of distinct sums by O_h((1+|A∩[0,x]|)^(h−1)): only tuples with repeated indices contribute to the discrepancy. After division by x^(h/3) this is O_h(x^(−1/3)) uniformly at large x. For h=1 the counts coincide. Hence the same compact-limit contradiction, with a constant factor h!, applies to the actual sumset counts. For h>3 the theorem as stated counts multiplicity.

## Uniform anti-concentration for the exponentially smoothed count

There is a fixed-shell version for the smooth observable

    L_(A,X)(t) = (tX)^(−1/3) Σ_(a∈A) exp(−a/(tX)),    1≤t≤λ.

Fix λ>1 and δ>0. There are m≥1, K<∞ and X₀ such that for all finite or infinite B₃ sets and all X≥X₀ with |A∩[0,X]|≥δX^(1/3), every real c and 0<η≤1 satisfy

    |{t∈[1,λ] : |L_(A,X)(t)−c|≤η}| ≤ K η^(1/m).                      (3)

The constants do not depend on c, X or the row. In particular the exponentially smoothed normalized count has a definite oscillation on this fixed shell, regardless of the longer horizon used for the raw counts.

On any compact subinterval of positive t, all derivatives of L_(A,X) converge locally uniformly to the derivatives of L_μ(t)=t^(−1/3)∫ exp(−x/t)dμ(x) along a vaguely converging scaled sequence. Indeed each differentiated kernel is an exponential times a polynomial in x with coefficients bounded on the t interval, with a uniformly small exponential tail by the polynomial mass bound. The same domination on compact complex neighborhoods in the right t half-plane shows L_μ is real analytic on (0,∞). The high count forces μ([0,1])≥δ. If L_μ is constant on any open interval, analytic continuation makes it constant everywhere. Its positive transform then forces exactly the forbidden homogeneous vertex measure above.

Consequently there are uniform m≥1 and κ>0 such that at every t∈[1,λ] and every sufficiently large admissible X, some derivative of order 1 through m has absolute value ≥κ. Otherwise choose converging t_j in the interval and scaled rows with the first j derivatives all smaller than 1/j. Their high-count limit has all positive-order derivatives zero at the limiting t, and is identically constant. Uniform upper bounds for derivatives up to m+1 now permit a partition into a bounded number of short intervals. On each one, a single derivative of order 1≤k≤m has constant sign and absolute value ≥κ/2.

For clarity, if a subset of one such interval where |f−c|≤η has length l>0, it contains k+1 points at mutual distance at least l/(3k): choosing a point excludes at most 2l/(3k) length before each next selection. Their divided difference of order k is bounded in magnitude by (k+1)η(3k/l)^k, since the divided difference of a constant is zero. It equals f^(k)(ξ)/k! at some intermediate point ξ. This bounds l by a constant times η^(1/k), hence by a constant times η^(1/m). Sum the bounded number of intervals to obtain (3). This analytic argument controls exponentially smoothed counts. The positive/negative orientation theorem above concerns the ordinary sharp cutoff.
