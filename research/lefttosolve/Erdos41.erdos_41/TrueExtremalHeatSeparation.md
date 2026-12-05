# A strict separation from the true finite B₃ vertex constant

Let B=limsup_N F₃(N)/N^(1/3) be the actual extremal B₃ constant for cardinalities of integer intervals, and let H be the gamma-normalized heat constant from [SmoothedVertexAndHighOrders.md](SmoothedVertexAndHighOrders.md). Then

    [(2/3)^(1/3) e^(−1/3) (1+1/126)/Γ(4/3)] B
       ≤ H ≤ (1−1/100000000) B,                                        (1)

and independently

    H ≥ (1−exp(−3/4))(3/4)^(−2/3)/Γ(4/3).                             (2)

The left factor in (1) is about 0.706529, and (2) is about 0.715786. The upper bound in (1) compares heat to the true vertex extremum even if B³ is strictly less than Green's 7/2 upper bound. By the exact high-order identification, the same strict comparison holds for the h-th root of the gamma-normalized extremal ordered h-sum count as h grows.

## Uniform strictness without knowing B

Normalize a tangent vertex measure by B rather than by (7/2)^(1/3). It is dominated in cumulative order by λ([0,t])=t^(1/3), and the same holds for every translated interval through the finite extremal bound. Bose–Chowla sets give B≥1: for each prime power q the discrete logarithms of θ+u, u∈F_q, relative to a primitive element in F_{q³}, give q elements of the cyclic group of order q³−1 when θ has degree three. Equality of three logs modulo q³−1 forces equality of the corresponding monic cubics evaluated at θ. The difference has degree at most two and hence is the zero polynomial, proving equality of the triples. Lifting the cyclic set to [0,q³−2] gives the claimed finite lower bound.

Every normalized tangent therefore has signed-triple density at most 2/B³≤2, and the restriction of its pair measure to vertices in [0,1] has L² norm ≤sqrt(2). Repeat the one-sided replacement proof and the Jensen lower bound in [TransportTripleDensityBound.md](TransportTripleDensityBound.md) with s=1/32768 and a=15/16. It gives at unit radius

    U=∫₀¹ (t^(1/3)−ν([0,t]))dt
      ≥ [(2J/9)G(s)−2]/(32768K),  J>22/25,
    K≤2s^(−1/3)+sqrt(2)[s^(−1/2)+16sqrt(2s/3)]<321.

Indeed the first two terms of the last expression are 64 and 256; its third term is less than one. The integral G(s)=∫₀^(1−s/a)w^(−1/3)/(1−w)dw admits the elementary lower bound

    G(s) ≥ log(a/s)+∫₀^(1/2)(w^(−1/3)−1)dw
         = 14log 2+log(15/8)+(3/2)2^(−2/3)−1/2 > 107/10.

For the last comparison, log 2>69/100 follows by retaining two terms in 2 arctanh(1/3), log(15/8)>14/23 by retaining one term in 2 arctanh(7/23), and (3/2)2^(−2/3)−1/2>44/100 by cubing. The resulting rational bound gives

    (4/3)U > (4/3)[(2/9)(22/25)(107/10)−2]/(32768·321) > 10^(−8).

After dilation the same estimate holds for r^(−4/3)U(r) at every r>0. Integration against the exponential kernel as in (1) of [SmoothedVertexAndHighOrders.md](SmoothedVertexAndHighOrders.md) proves the upper bound in (1).

## Lower comparison from interval concentration and reflection

Select extremal rows of diameter at most N whose normalized vertex mass tends to B. Passing to a subsequence, their empirical measures on [0,1] normalized by B N^(1/3) converge to a probability μ. Every interval I satisfies μ(I)≤|I|^(1/3). In particular the probability of |x−1/2|≤r is at most (2r)^(1/3) for 0≤r≤1/2. The layer-cake identity gives

    ∫|x−1/2|² dμ ≥ ∫₀^(1/2) 2r[1−(2r)^(1/3)]dr = 1/28.

The original row and the reflection a↦N−a are both admissible. At least one of their exponential sums is at least the average. In the limit, for every t>0,

    H/B ≥ t^(1/3) exp(−t/2) ∫cosh(t(x−1/2))dμ / Γ(4/3)
        ≥ t^(1/3) exp(−t/2) (1+t²/56) / Γ(4/3).

Take t=2/3 to obtain the lower bound in (1). Applying layer cake separately to each even moment gives the optional sharper factor Σ_{j≥0}(t/2)^(2j)/[(2j)!(6j+1)] in place of 1+t²/56.

Finally, let S_q be a cyclic Bose–Chowla set from the first paragraph. Each cyclic translate, lifted to [0,q³−2], remains an integer B₃ set. Averaging exp(−x/R) over all such translates at R=(q³−1)/t gives exactly q/(q³−1) times the complete exponential sum over the interval. After dividing by R^(1/3) the limit is (1−e^(−t))t^(−2/3). Take t=3/4 for (2).
