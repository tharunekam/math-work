# A signed test function improves the upper triple-sum density bound

Let C₃ be the limiting upper extremum of |3A∩[0,N]|/N over integer B₃ sets. With the notation and Green vertex bound of [ExtremalTripleSumDensity.md](ExtremalTripleSumDensity.md), the smooth signed test below gives

    C₃ ≤ (7/12) Γ(4/3)³ − 1/110000 < 0.415367.                         (1)

Keeping the unevaluated integral in (5) gives an upper bound approximately 0.41536617. This is an upper bound for the actual represented labels, including arbitrary changing finite rows. The explicit deficit is relative to the integrated classical vertex-count envelope. It does not decide the infinite critical-density question.

## Testing the vertex-cumulative deficit directly

Use a limiting vertex measure normalized by B₀=(7/2)^(1/3), denoted ν. It has ν([0,t])≤t^(1/3), and its signed-triple pushforward has density bounded above by 4/7. Let λ([0,t])=t^(1/3), define D(t)=t^(1/3)−ν([0,t]) on [0,1], and set J=Γ(4/3)²/Γ(5/3). Put s=1/33 and a=14/15. Define ψ(z)=1 on [0,a], decreasing linearly thereafter to zero at z=1 and equal to zero for z≥1. Let k be the tent on [0,2s] with height one at s and slope of absolute value 1/s. We use

    φ(x,y,z)=ψ(z) k(z−x−y).

On nonnegative coordinates its support is contained in [0,1]³. As a function of x, y, or z separately it vanishes at the upper endpoint 1. The Lipschitz constants in those coordinates are at most 1/s, 1/s, and 1/s+15, respectively. For any Lipschitz f on [0,1] with f(1)=0, integration by parts (or Fubini applied to f(t)=−∫_t¹ f′) gives

    |∫f d(λ−ν)| ≤ Lip(f) ∫₀¹ D(t)dt.

Both measures have total mass at most one on that interval. Replacing the three factors individually therefore gives

    |∫φ dλ³−∫φ dν³| ≤ (3/s+15) ∫₀¹D(t)dt.                              (2)

The signed pushforward bound and ∫k=s give ∫φ dν³≤4s/7.

## An explicit lower bound against the homogeneous model

The sum of the first two λ-coordinates has cumulative Ju^(2/3) and density (2J/3)u^(−1/3). For each 0<u<a−2s the whole tent lies in z≤a and the λ density in z is at least (u+2s)^(−2/3)/3. Consequently

    ∫φ dλ³ ≥ (2J/9)s G,
    G=∫₀^(a−2s) u^(−1/3)(u+2s)^(−2/3) du
     =∫₀^r 3t/(1−t³) dt,           r³=72/77.                            (3)

The substitution is t³=u/(u+2s). We certify the elementary rational bounds J>22/25 and G>86/25. Indeed J is the area under (1−x³)^(1/3) for 0≤x≤1. Right Riemann rectangles with 256 equal widths and heights rounded down to thousandths give 225433/256000>22/25. Each rectangle height is certified by cubing its numerator. For G, expand the positive geometric series and keep 128 terms. Since r²>191/200,

    G ≥ Σ_(k=0)^127 3r²(72/77)^k/(3k+2)
      ≥ 3448743/1000000 > 86/25.                                       (4)

The middle numerator sums the 128 downward-rounded millionths. [TripleDensitySmooth.lean](finite-packing/TripleDensitySmooth.lean) gives the full integer data and comparisons.

Combining (2) and (3) yields

    ∫₀¹D(t)dt ≥ [(2J/9)G−4/7]/(33·114).                                (5)

The convolution comparison (4) in [ExtremalTripleSumDensity.md](ExtremalTripleSumDensity.md) shows that an area deficit U in the normalized vertex cumulative lowers the distinct triple count bound by at least (7J/18)U. Thus the right side of (1) follows, since the lower bounds in (4) and J>22/25 give

    [7(22/25)/18] [(2/9)(22/25)(86/25)−4/7]/(33·114) > 1/110000.

The underlying signed test is applied to a limiting measure, and the 256 rectangle and 128 series bounds are finite integer computations.
