# An adaptive Fourier lower bound from an exact fifth-convolution readout

Let A be an n-site ordinary B₃ row in an integer interval of diameter L, n large, and let S be a uniformly random subset of A (independent fair bits). There are absolute c,c'>0 with the following property with probability at least 1−exp(−c'n). For every S'⊆A differing from S at at most n/32 sites, write m=|S'| and

    r(x)=#{a+b+c−u−v=x : a,b,c,u,v∈S'},    H_m=6m²−9m+4.

For every trigonometric polynomial P(x)=Σ_{j=1}^k b_j exp(2πi θ_j x) with arbitrary complex amplitudes and arbitrary real frequencies, even chosen *after* seeing S', if k≤c n/log(2L+4), then

    Σ_{x∈A outside E} |r(x)−P(x)|² ≥ c' n⁵

for every set E of at most n/32 erased readout positions. Constants can be decreased throughout. For a fixed-size uniform mask of floor(n/2) elements the same statement holds with adjusted constants. The fifth convolution and readout positions are integer objects. Neither a Fourier grid nor an amplitude bound is assumed for P.

## Exact readout on the original row

For x∈A the triple equality a+b+c=x+u+v forces equality of three-multisets in A. Thus r(x)=0 when x∉S', and for x∈S' it counts permutations of (x,u,v). The cases of two distinct partners outside x, two equal partners outside x, one partner equal to x, and two partners equal to x contribute 6(m−1)(m−2), 3(m−1), 6(m−1), and 1 respectively. Hence r(x)=H_m 1_{S'}(x) on the whole parent row when m≥1. This formula is independent of the positions of the sites.

## Counting all adaptive real-frequency readouts

Translate the row into [0,L]; absorb the translation into the amplitudes. At every integer x the value Re P(x)−t is a real polynomial of degree ≤L+1 in 4k+1 real parameters: the real/imaginary coordinates of b_j and exp(2πiθ_j), and the threshold t. Allowing the phase coordinates to vary freely can only increase the number of attainable binary masks. On the finite row every threshold classification using strict > can be represented with all signs nonzero by increasing t very slightly. By Warren's sign-pattern theorem with n polynomials and s=4k+1≤n real variables, the total number of binary threshold readouts is at most (4e(L+1)n/s)^s. This bound includes all frequencies and amplitudes jointly. See [Warren's theorem, statement and hypotheses](https://people.cs.uchicago.edu/~laci/reu04/dm.pdf), Theorem 18.8.

For k≥1 and k≤n/(200 log(2L+4)), the logarithm of this count is at most 0.075n: use s≤5k, n≤L+1 and log(4e(L+1)n)≤3log(2L+4). A binary Hamming ball of radius floor(n/8) has size ≤exp(n h(1/8)) where h is the binary entropy using natural logarithms and h(1/8)<0.377. Dividing the union bound by 2^n proves that, except with exponentially small probability, S is at distance greater than n/8 from every threshold readout. The k=0 case uses only the constant classifiers. A fair mask also has size between 2n/5 and 3n/5 except with exponentially small probability. Conditioning on its central size costs at most n+1 in probability. Changing n/32 mask bits and erasing n/32 test positions still leaves at least n/16 genuine disagreements with every classifier. Use threshold H_m/2 on Re P at the surviving positions. Each disagreement contributes at least H_m²/4 to the squared error; m is comparable to n.

## Residual Fourier mass, and one thinning for all long intervals

Embed the integer interval into a cyclic group of period M>3L, so that the ordinary B₃ condition remains valid modulo M. Its modular fifth convolution has the same readout on A. For any adaptively chosen set T of at most k frequencies, take for P the Fourier reconstruction of the modular fifth convolution on those modes. Parseval gives

    (1/M) Σ_{t∉T} |Σ_{a∈S'} exp(2πita/M)|¹⁰ ≥ c' n⁵.

In particular the lower bound survives removal of the k largest Fourier coefficients. It holds for every suitable M simultaneously, since the successful event was avoidance of *all real-frequency* readouts. This controls the residual after the principal modes are removed. It does not assert that removing the zero mode makes the remainder larger than every constant multiple of n⁵.

For an infinite ordinary B₃ row, thin once by independent fair bits at every rank. Almost surely, at every sufficiently large dyadic rank endpoint N, the preceding result and the positive retained fraction hold simultaneously on every rank interval I⊆[1,N] of length l≥K log N for a sufficiently large absolute K. There are at most N² intervals, each failure costs exp(−c'l); a union bound is summable on dyadic N. The frequency budget on I is c l/log(2 diam(A_I)+4). Recombining adjacent dyadic endpoints gives the same statement at every large integer endpoint with an adjusted K. A positive lower cubic counting density of A passes to this one global thinning. Thus if an unrestricted counterexample to Erdős 41 exists, another exists with the all-window robust spectral property. The theorem supplies a necessary normal form for a possible counterexample. It gives no contradiction with that existence.

The dependence on physical diameter matters for real frequencies. On the ordinary B₃ row {1,4,…,4^(n−1)} a single cosine has enough choices of frequency to sign-classify all 2^n masks: choose successive base-four digits of the phase to be 0 or 2. At each inspected power the remaining tail is at most 1/6, placing the phase in one of the two arcs with opposite cosine signs.

## Off-site readout on arbitrary two background blocks

The same successful mask produces a lower bound entirely on signed integers *outside* the parent B₃ set, with order-one values. Take A as the anchor row and take any two nonempty finite background sets B,C in a common ordinary B₃ set containing A, with A,B,C pairwise disjoint. The background may lie at any remote scales. Put U={a+b−c:a∈A,b∈B,c∈C}. All |A||B||C| values are distinct: signed uniqueness identifies the negative site and the unordered positive pair, and the disjoint blocks recover the two positive roles. Also no value is a site of the common B₃ set, by the pair-sum uniqueness implied by B₃. For the signed convolution h=1_{S'}*1_B*1_{−C}, this gives

    h(a+b−c)=1_{S'}(a).

For each fixed b,c, any k-mode predictor P(a+b−c) is still a k-mode predictor on the original anchor row; translation changes only amplitudes. The mask proof at threshold 1/2 gives ≥n/16 errors of magnitude ≥1/2, allowing recalculated S' and up to n/32 adversarial anchor-position erasures in *each* background fibre. Summing gives squared error ≥n|B||C|/64 on genuine outside-site positions. Even allowing an independently chosen predictor per ordered background pair changes nothing. This works at once for all choices and all thinnings of B and C, since the single successful event concerns only the anchors.

For a common cyclic embedding M that preserves all the triple equalities (e.g. M>3 times the diameter of the entire finite union), the full Parseval energy of f_{S'} f_B conjugate(f_C) is exactly m|B||C| when normalized by 1/M. Its energy outside any k selected frequencies is at least n|B||C|/64, an absolute fraction of its full energy. The background sets may be singletons or contain arbitrarily many sites at independently prescribed scales. The all-rank-window thinning above therefore yields a simultaneous, off-site, mixed-sign obstruction for any possible bounded-cubic row. This argument uses three distinct physical roles, and its lower bound survives removing every actual site of the global set.

## Exact continuous one-frequency tests

For each finite test row we enumerated rational changes of cyclic phase order t(a_i−a_j)∈Z for 0≤t≤1/2. In each intervening cell the attainable strict threshold patterns of one freely phased and scaled cosine are exactly the cyclic consecutive arcs, including the empty and full sets. Reflection handles t>1/2; threshold ties and coincident phases add no patterns because any strict sign pattern persists after a small perturbation. The calculation uses an exact rational mediant sample in each cell. It classifies every mask of the 17-site test row (all are attained), and finds exactly 427 balanced masks of the 19-site row which no single real frequency can classify. The integer enumeration verifies the fifth-convolution readout on selected explicit masks. Extending each test row by seven separated sites also checks 432 true outside-site signed locations, twelve separate background fibres per row, and all 5876 triple classes of the augmented rows. These finite tests illustrate the classification issue; the growing-budget theorem uses Warren's bound above.
