# Endpoint four-vertex estimate and square-integrable pair densities

The signed (++−) interval capacity of an integer B₃ tangent implies a stronger conclusion than the 5/6-energy bound recorded in StationaryFourPointRatioEnergy.md. All bounded-window pair-sum and pair-difference measures have L² densities. This holds for every physical tangent, with no stationarity or lower-density assumption.

Let μ be a vague limit of R^(−1/3)∑_{a∈A}δ_(a/R), allowing the finite B₃ input to vary. Then for any interval I and any translate,

    μ^⊗3{a+b−c∈I} ≤ 2|I|.

First restrict all three coordinates to compact windows, discard the O(R^(2/3)) repeated negative-vertex tuples, and use uniqueness of the negative vertex and unordered positive pair of each unresolved signed value. Open interval approximation and increasing compact windows give the bound. The same estimate holds after reflection and permutation.

## The full four-weight inequality

Let f₁,…,f₄∈L⁴(μ), initially bounded with compact support. On the event a+b−c−d∈I fix any one of its four entries. The other three have the indicated signed capacity, possibly after reflection. For each i, integration of |f_i|⁴ over the four-entry event is at most 2|I| ∫|f_i|⁴ dμ. Applying Hölder to this very event gives

    ∫_{a+b−c−d∈I} |f₁(a)f₂(b)f₃(c)f₄(d)| dμ^⊗4
       ≤ 2 |I| ∏ ||f_i||_(L⁴(μ)).

Truncation extends the bound to general L⁴ functions in its interval form. Thus the weighted four-term convolution has a bounded density with norm at most the displayed product times two.

In particular let η=(fμ)*(gμ), or η=(fμ)*~(gμ), with bounded compactly supported complex weights and ~ denoting conjugate reflection. Apply the inequality to η*~η and its total-variation majorant to obtain

    ||η||²_(L²(dx)) ≤ 2 ||f||_(L⁴(μ))² ||g||_(L⁴(μ))².

One direct justification uses a nonnegative smooth approximate identity φ_ε of integral one. Then ||η*φ_ε||²₂ integrates φ_ε*~φ_ε against η*~η and has the same uniform upper bound. Weak L² compactness and distributional convergence imply that η has such a density. Density in L⁴ and the uniform bilinear estimate extend the associated L² pair operator by completion. Using f=g and Plancherel this also gives the weighted endpoint extension estimate

    ∫_R | Fourier(f μ)(ξ) |⁴ dξ ≤ 2∫ |f|⁴ dμ

for compactly supported integrable f and, by bounded extension, for all f∈L⁴(μ). The completion interpretation is needed when fμ is not globally a finite measure. On positive physical windows, the ordinary (unweighted) pair-sum law is locally in L²; nonnegative summands are bounded whenever their sum is bounded. Its squared L² norm on [0,R] is at most 2μ([0,R]), hence O(R^(1/3)). The global unrestricted difference cloud may include vertices at arbitrarily large positions; the compact-window assumption in the pair-difference assertion matters.

## Physical four-point recurrences and chord ratios

If B,C are nonzero bounded-window submeasures of μ restricted by bounded densities, the mismatch of two independently sampled B+C pairs has continuous density, equal to (B*C)*~(B*C). Its value at zero is ||B*C||²₂, finite and strictly positive. This follows from translation continuity in L². In particular a four-independent-vertex small-ball probability has a strictly positive linear asymptotic at zero, with its explicit L² constant; the corresponding integral of min(L,1/|s|) has leading term 2||B*C||²₂ log L. All conclusions use the usual unnormalized masses unless they are divided by the product masses.

For four independent vertices grouped into two chords, let their positive-length densities g₁,g₂ be restricted to compact length windows in (0,∞). They belong to L². The ratio of the first chord length to the second has density

    H(s)=∫_0^∞ t g₁(st)g₂(t) dt,  s>0.

On compact positive s-intervals, dilation is strongly continuous on L² and t g₂(t) belongs to L², so H is continuous. For identical nonzero chord laws and the same window, H(1)=∫t g(t)²dt is finite and positive. Thus here the linear asymptotic at ratio one has an actual finite coefficient for each tangent. This corrects the weaker regularity conclusion in the earlier 5/6-energy approach; no rate in translation continuity is asserted.

## What is still missing at the integer root

These are critical continuum endpoint estimates obtained from actual integer signed capacity. The finite discrete Fourier fourth moment at all frequencies also has exact pair diagonals, so the argument concerns physical limiting pair densities and does not supply a uniform full-frequency fourth-moment gain at finite size. A strictly positive limiting small-ball coefficient does not force the integer mismatch to equal zero. The unrestricted root remains open.
