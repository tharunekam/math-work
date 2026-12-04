# Upper bounds from exact rational-price tails

For a positive difference n<2^l, let f(θ,n) be the minimum over its
signed expansions of θP+(1−θ)N, where P and N denote positive and
negative term counts. The archived sharp splice shows that if the
integer balanced radius exceeds m then f(θ,n)≥m for some θ in [0,1].
The finite experiment counts scalar-price events exactly to bound the
number of such n. The final union over prices is an upper bound and a
center-difference proof still needs its geometric prefix and room checks.

## Integer recurrence

At price θ=a/d let F(n)=d f(a/d,n), charging a for positive terms and
d−a for negatives. Canonical signed binary digits give F(2n)=F(n) and

    F(2n+1)=min(F(n)+a,F(n+1)+d−a).

The price of a terminal positive power is already included, since
F(1)=a. Write Δ=F(n+1)−F(n). Appending a signed unit to either
neighbor's representation gives −(d−a)≤Δ≤a; the initial pair is
(0,a). If k=min(a,Δ+d−a), the two binary children are

    (F, k),    (F+k, Δ−k).

Thus only d+1 relative states are needed. The program propagates the
exact integer count separately for each absolute cost. A cost above a
chosen cap is stored at the cap: k is nonnegative, so all threshold
queries at or below the cap remain exact. Fixed 512-bit additions
include an overflow check, and each emitted histogram checks total
mass 2^l. The numerical experiments evaluated both sides of 1/2 directly.

## Covering a continuum of maximizing prices

The function f(θ,n) is concave in θ. For n>0 it has endpoint values
f(0,n)=0 and f(1,n)=1. A nonnegative ordinary binary expansion and
the expansion 2^l−(2^l−n) show that if f(θ,n)≥m then

    m/l ≤ θ ≤ 1−(m−1)/(l−1).

Fix a test price φ=a/d. If θ≥φ, concavity gives
d f(φ,n)≥am/θ. If θ≤φ, it gives
d f(φ,n)≥d+(m−1)(d−a)/(1−θ). For an integer detector threshold k
put t=k−1+1/1024. The event d f(φ,n)≥k must therefore occur whenever
a maximizing price in the following interval attains value at least m:

    1−(m−1)(d−a)/(t−d) ≤ θ ≤ am/t.

On the left use zero when t≤d, and intersect with the required price
domain above. Detectors used here have k≤dm. The positive 1/1024
margin allows closed interval endpoints while exploiting integrality.

Every detector cost is its exact scalar tail population. A finite
weighted interval-cover dynamic program chooses detectors covering
the whole required maximizing-price range and sums their populations.
The coverage, rather than optimality of this choice, certifies the
upper bound. Each row of scalar-tail-refined.json records its actual
detectors, intervals and exact event sizes. The audit checks the
interval inequalities directly, recomputes tails from the temporary
histograms, compares to the full integer counts where available,
and compares 20 scalar histograms to naive signed-mask enumeration.

The 95 rational test prices include reduced small-denominator fractions
and targeted refinement near 1/2. The principal comparison widths are
floor(4.1h), where h=m+1. Added windows include all l from 60 through
66 at h=16, 78 through 83 at h=20, and 119 through 125 at h=30.

Compile scalar_price_distribution.cpp using a C++17 compiler with
-O3. Given an executable in /tmp/coin_scalar_dist_ad14137, reproduce
the refined finite computation from this directory as follows.

```bash
python build_scalar_tables.py /tmp/coin_scalar_dist_ad14137 /tmp/coin_refined_tables
python scalar_tail_cover.py /tmp/coin_refined_tables scalar-tail-refined.json
python verify_scalar_tail.py /tmp/coin_scalar_dist_ad14137 /tmp/coin_refined_tables scalar-tail-refined.json scalar-tail-audit.json
```
