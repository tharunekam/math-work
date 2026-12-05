# Smoothed vertex counts and high-order sums of integer B₃ sets

Let B₀=(7/2)^(1/3), ρ=1129/1130, and G=Γ(4/3). The classical B₃ interval bound by itself gives smoothed vertex bounds with factor one. The [signed transport estimate](TransportTripleDensityBound.md) improves both bounds by the factor ρ, uniformly over all changing integer B₃ sets A⊂[0,∞):

    limsup_{R→∞} sup_A R^(−4/3) Σ_{a∈A}(R−a)₊  ≤ (3/4)B₀ρ,
    limsup_{R→∞} sup_A R^(−1/3) Σ_{a∈A} exp(−a/R) ≤ B₀Gρ.             (1)

For an arbitrary infinite increasing B₃ sequence (a_n) these bounds imply

    limsup_{n→∞} a_n/n³ ≥ (2/7)(1130/1129)³.                           (2)

Indeed, an eventual cap a_n≤D n³ gives a lower asymptotic vertex count D^(−1/3)x^(1/3), up to the harmless finite initial ranks. Its integral contradicts (1) if D falls below (2). This is an asymptotic statement about the tail; it is independent of numerical finite-prefix cubic-deadline optima. No optimality of this constant is asserted.

## The scaled one-factor inequality

Let ν be any subsequential vertex limit in the physical coordinate scaled by R, normalized by B₀. Let λ([0,x])=x^(1/3) and write U(r)=∫₀ʳ(λ([0,t])−ν([0,t]))dt. The proof of (3) of [TransportTripleDensityBound.md](TransportTripleDensityBound.md) applies after every positive dilation and gives

    U(r) ≥ u₀ r^(4/3),
    u₀=[(2/9)(22/25)(743/200)−4/7]/[22(1061/100)] > 3/(4·1130).       (3)

Write α≼β when α([0,x])≤β([0,x]) for every x≥0. Convolution with a nonnegative measure preserves this order. Since λ³=G³ dx (superscripts here denote convolution powers), (3) gives

    ν≼λ,                     ν*λ³ ≼ ρ λ⁴.                              (4)

In fact (ν*dx)([0,r])=∫₀ʳν([0,t])dt, whereas (λ*dx)([0,r])=3r^(4/3)/4. Formula (3) proves the first part of (1) after returning to changing discrete sets. Integrating the same inequality against exp(−r) and applying Fubini twice gives ∫exp(−x)dν≤ρG. The locally uniform O(1+x^(1/3)) growth from the finite B₃ size bound makes the exponential tails negligible in testing changing discrete measures, which gives the second part.

## Repeated smoothing and ordered h-sum counts

Let Q_h(A,N) count ordered h-tuples of elements of A, allowing repetitions, whose sum is at most N. For each fixed h≥3,

    limsup_{N→∞} sup_A Q_h(A,N)/N^(h/3)
      ≤ B₀^h [G^h/Γ(1+h/3)] (1−12/(7·2620·G³)) ρ^(h−3).             (5)

The previous three-sum result, applied at every dilation, is ν³≼[1−12/(7·2620·G³)]λ³. After using that estimate once inside ν^h, at least three λ factors are available. Apply (4) to the next ν and any three λ factors. Each replacement leaves an additional λ available and contributes the factor ρ. Iterate h−3 times. Finally λ^h([0,N])=G^h N^(h/3)/Γ(1+h/3). The convolutions here count ordered tuples. For h>3 the B₃ assumption does not identify tuples that share a sum.

## The exact exponential rate of the high-order extrema

The link with exponential weighting also identifies the limiting constant even when h grows. Define

    H=G^(−1) limsup_{R→∞} sup_A R^(−1/3) Σ_{a∈A} exp(−a/R),
    B_h=G^(−h) Γ(1+h/3) limsup_{N→∞} sup_A Q_h(A,N)/N^(h/3).

Then H≤ρB₀, and

    lim_{h→∞} B_h^(1/h) = H.                                           (6)

Moreover the joint limsup, over integers h→∞ and N/h→∞, of

    [Γ(1+h/3) sup_A Q_h(A,N)/(G^h N^(h/3))]^(1/h)

also equals H. The definitions permit different optimizing sets for every h, N, and R.

For the lower bound fix h and apply the identity

    [Σ_{a∈A}e^(−a/R)]^h = (1/R) ∫₀∞ e^(−x/R) Q_h(A,x)dx.

Beyond a fixed x₀, the definition of B_h bounds every Q_h(A,x) by (B_h+ε)G^h x^(h/3)/Γ(1+h/3). The contribution from [0,x₀] is O_{x₀,h}(1/R) uniformly in A. Integrating the upper bound, dividing by R^(h/3), and taking suprema and a limsup gives H^h≤B_h.

For the upper bound use Q_h(A,N)≤exp(N/R)[Σ_{a∈A}exp(−a/R)]^h and choose R=3N/h. If N/h→∞ the heat limit bounds the bracket by (H+o(1))G R^(1/3), uniformly in A. Stirling's formula gives Γ(1+h/3)^(1/h)(3e/h)^(1/3)→1. This proves the joint upper bound. For each fixed h one may equivalently take N→∞ first in the same exponential estimate, then h→∞. The pointwise lower bound H^h≤B_h and a diagonal choice N≥h² giving each fixed-h limsup arbitrarily closely yield both (6) and the joint lower bound.
